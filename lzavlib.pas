unit lzavlib;

{
  LZAV block-stream wrapper. Uses the pure Pascal LZAV port (unit Lzav),
  so no .o/.obj files, libc or LibImport are needed on Win32 or Win64.

  On-disk format is unchanged:
    repeat [OriginalSize: Int32][CompressedSize: Int32][CompressedData]
}

interface

uses
  Windows, Math, System.SysUtils, System.Classes, Lzav;

const
  // Error codes (re-exported from Lzav for existing callers)
  LZAV_E_PARAMS = Lzav.LZAV_E_PARAMS; // Incorrect function parameters
  LZAV_E_SRCOOB = Lzav.LZAV_E_SRCOOB; // Source buffer out of bounds
  LZAV_E_DSTOOB = Lzav.LZAV_E_DSTOOB; // Destination buffer out of bounds
  LZAV_E_REFOOB = Lzav.LZAV_E_REFOOB; // Back-reference out of bounds
  LZAV_E_DSTLEN = Lzav.LZAV_E_DSTLEN; // Decompressed length mismatch
  LZAV_E_UNKFMT = Lzav.LZAV_E_UNKFMT; // Unknown stream format
  LZAV_E_PTROVR = Lzav.LZAV_E_PTROVR; // Pointer overflow

type
  TLzavDecompressionStream = class(TStream)
  private
    FSourceStream: TStream;
    FOwnsSource: Boolean;
    FBuffer: TBytes;
    FBufferPos: Integer;
    FBufferSize: Integer;
    FEndOfStream: Boolean;

    procedure LoadNextBlock;
  protected
    function GetSize: Int64; override;
  public
    constructor Create(AInput: TStream; AOwnsSource: Boolean = False);
    destructor Destroy; override;

    function Read(var Buffer; Count: Longint): Longint; override;
    function Write(const Buffer; Count: Longint): Longint; override;
    function Seek(const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

  { TLzavCompressionStream }
  TLzavCompressionStream = class(TStream)
  private
    FDestStream: TStream;
    FOwnsDest: Boolean;
    FBlockSize: Cardinal;
    FBuffer: TBytes;
    FBufferPos: Integer;
    FBufferSize: Integer;
    FTotalWritten: Int64;
    FFinalized: Boolean;

    procedure FlushBuffer;
    procedure WriteBlock(const Data; Size: Integer);
  protected
    function GetSize: Int64; override;
  public
    constructor Create(AOutput: TStream; AOwnsDest: Boolean = False;
      ABlockSize: Cardinal = 64 * 1024);
    destructor Destroy; override;
    procedure Finalize;

    function Read(var Buffer; Count: Longint): Longint; override;
    function Write(const Buffer; Count: Longint): Longint; override;
    function Seek(const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

procedure CompressLzavStream(InStream, OutStream: TStream; ssize: Int64;
  blocksize: Cardinal);

implementation

{ TLzavCompressionStream }

constructor TLzavCompressionStream.Create(AOutput: TStream; AOwnsDest: Boolean;
  ABlockSize: Cardinal);
begin
  inherited Create;
  FDestStream := AOutput;
  FOwnsDest := AOwnsDest;
  FBlockSize := ABlockSize;
  FBufferPos := 0;
  FBufferSize := 0;
  FTotalWritten := 0;
  FFinalized := False;
  SetLength(FBuffer, FBlockSize);
end;

destructor TLzavCompressionStream.Destroy;
begin
  if not FFinalized then
    Finalize;
  if FOwnsDest then
    FreeAndNil(FDestStream);
  inherited;
end;

procedure TLzavCompressionStream.FlushBuffer;
begin
  if FBufferPos > 0 then
  begin
    WriteBlock(FBuffer[0], FBufferPos);
    FBufferPos := 0;
    FBufferSize := 0;
  end;
end;

procedure TLzavCompressionStream.WriteBlock(const Data; Size: Integer);
var
  OutBuffer: Pointer;
  CompressedSize, MaxOutSize: Integer;
begin
  if Size <= 0 then
    Exit;

  MaxOutSize := lzav_compress_bound_hi(Size);
  GetMem(OutBuffer, MaxOutSize);
  try
    CompressedSize := lzav_compress_hi(@Data, OutBuffer, Size, MaxOutSize);
    if CompressedSize <= 0 then
      raise Exception.CreateFmt('LZAV compression failed with error code: %d',
        [CompressedSize]);

    // Write: OriginalSize, CompressedSize, CompressedData
    FDestStream.WriteBuffer(Size, SizeOf(Size));
    FDestStream.WriteBuffer(CompressedSize, SizeOf(CompressedSize));
    FDestStream.WriteBuffer(OutBuffer^, CompressedSize);

    Inc(FTotalWritten, Size);
  finally
    FreeMem(OutBuffer);
  end;
end;

procedure TLzavCompressionStream.Finalize;
begin
  if not FFinalized then
  begin
    FlushBuffer;
    FFinalized := True;
  end;
end;

function TLzavCompressionStream.Read(var Buffer; Count: Longint): Longint;
begin
  raise Exception.Create('TLzavCompressionStream is write-only');
end;

function TLzavCompressionStream.Write(const Buffer; Count: Longint): Longint;
var
  SrcPtr: PByte;
  Remaining, BytesToCopy: Integer;
begin
  if FFinalized then
    raise Exception.Create('Stream has been finalized and cannot be written to');

  Result := 0;
  SrcPtr := @Buffer;
  Remaining := Count;

  while Remaining > 0 do
  begin
    BytesToCopy := Min(Remaining, Integer(FBlockSize) - FBufferPos);
    Move(SrcPtr^, FBuffer[FBufferPos], BytesToCopy);

    Inc(FBufferPos, BytesToCopy);
    Inc(SrcPtr, BytesToCopy);
    Dec(Remaining, BytesToCopy);
    Inc(Result, BytesToCopy);

    // If buffer is full, compress and write it
    if FBufferPos = Integer(FBlockSize) then
      FlushBuffer;
  end;
end;

function TLzavCompressionStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  raise Exception.Create('TLzavCompressionStream does not support seeking');
end;

function TLzavCompressionStream.GetSize: Int64;
begin
  Result := FTotalWritten;
end;

{ Console progress helpers }

procedure ClearConsoleLine;
var
  ConsoleHandle: THandle;
  ConsoleInfo: CONSOLE_SCREEN_BUFFER_INFO;
  Written: DWORD;
  LineLength: Integer;
  CursorPosition: COORD;
begin
  ConsoleHandle := GetStdHandle(STD_OUTPUT_HANDLE);
  if GetConsoleScreenBufferInfo(ConsoleHandle, ConsoleInfo) then
  begin
    LineLength := ConsoleInfo.dwSize.X;
    CursorPosition := ConsoleInfo.dwCursorPosition;

    CursorPosition.X := 0;
    SetConsoleCursorPosition(ConsoleHandle, CursorPosition);

    FillConsoleOutputCharacter(ConsoleHandle, ' ', LineLength,
      CursorPosition, Written);
    FillConsoleOutputAttribute(ConsoleHandle, ConsoleInfo.wAttributes,
      LineLength, CursorPosition, Written);
    SetConsoleCursorPosition(ConsoleHandle, CursorPosition);
  end;
end;

procedure UpdateProgress(sSize, TotalBytesProcessed, TotalCompressedSize: Double);
var
  Progress: Double;
  CompressionRatio: Double;
begin
  if sSize > 0 then
  begin
    Progress := (TotalBytesProcessed / sSize) * 100;
    ClearConsoleLine;
    if IsConsole then
      Writeln(Format('Progress: %.2f%%', [Progress]));
    CompressionRatio := 0;
    if TotalBytesProcessed > 0 then
      CompressionRatio := (TotalCompressedSize / TotalBytesProcessed) * 100;
    if IsConsole then
      Writeln(Format(' | Compression Ratio: %.2f', [CompressionRatio]));
  end;
end;

{ CompressLzavStream }

procedure CompressLzavStream(InStream, OutStream: TStream; ssize: Int64;
  blocksize: Cardinal);
var
  InBuffer, OutBuffer: Pointer;
  ReadSize, CompressedSize, MaxOutSize: Integer;
  TotalBytesProcessed, TotalCompressedSize: Int64;
begin
  GetMem(InBuffer, blocksize);
  MaxOutSize := lzav_compress_bound_hi(blocksize);
  GetMem(OutBuffer, MaxOutSize);

  TotalBytesProcessed := 0;
  TotalCompressedSize := 0;

  try
    repeat
      ReadSize := InStream.Read(InBuffer^, blocksize);
      if ReadSize <= 0 then
        Break;

      CompressedSize := lzav_compress_hi(InBuffer, OutBuffer, ReadSize,
        MaxOutSize);
      if CompressedSize <= 0 then
        raise Exception.CreateFmt('LZAV compression failed with error code: %d',
          [CompressedSize]);

      // Write: OriginalSize, CompressedSize, CompressedData
      OutStream.WriteBuffer(ReadSize, SizeOf(ReadSize));
      OutStream.WriteBuffer(CompressedSize, SizeOf(CompressedSize));
      OutStream.WriteBuffer(OutBuffer^, CompressedSize);

      TotalBytesProcessed := TotalBytesProcessed + ReadSize;
      TotalCompressedSize := TotalCompressedSize + CompressedSize;
      UpdateProgress(ssize, TotalBytesProcessed, TotalCompressedSize);
    until False;
  finally
    FreeMem(InBuffer);
    FreeMem(OutBuffer);
  end;
end;

{ TLzavDecompressionStream }

constructor TLzavDecompressionStream.Create(AInput: TStream;
  AOwnsSource: Boolean);
begin
  inherited Create;
  FSourceStream := AInput;
  FOwnsSource := AOwnsSource;
  FBufferPos := 0;
  FBufferSize := 0;
  FEndOfStream := False;
  SetLength(FBuffer, 0);
end;

destructor TLzavDecompressionStream.Destroy;
begin
  if FOwnsSource then
    FreeAndNil(FSourceStream);
  inherited;
end;

procedure TLzavDecompressionStream.LoadNextBlock;
var
  OriginalSize, CompressedSize, DecompressedSize: Integer;
  CompressedBuffer: TBytes;
begin
  if FEndOfStream then
    Exit;

  // Read original size
  if FSourceStream.Read(OriginalSize, SizeOf(OriginalSize)) <>
    SizeOf(OriginalSize) then
  begin
    FEndOfStream := True;
    Exit;
  end;

  // Read compressed size
  if FSourceStream.Read(CompressedSize, SizeOf(CompressedSize)) <>
    SizeOf(CompressedSize) then
    raise Exception.Create('Incomplete compressed size');

  if (OriginalSize <= 0) or (CompressedSize <= 0) then
    raise Exception.CreateFmt('Corrupt LZAV block header (%d, %d)',
      [OriginalSize, CompressedSize]);

  // Read compressed data
  SetLength(CompressedBuffer, CompressedSize);
  if FSourceStream.Read(CompressedBuffer[0], CompressedSize) <> CompressedSize then
    raise Exception.Create('Incomplete compressed block');

  // Decompress
  SetLength(FBuffer, OriginalSize);
  DecompressedSize := lzav_decompress(@CompressedBuffer[0], @FBuffer[0],
    CompressedSize, OriginalSize);

  if DecompressedSize < 0 then
    raise Exception.CreateFmt('LZAV decompression failed with error code: %d',
      [DecompressedSize]);

  if DecompressedSize <> OriginalSize then
    raise Exception.CreateFmt('Size mismatch: expected %d, got %d',
      [OriginalSize, DecompressedSize]);

  FBufferSize := DecompressedSize;
  FBufferPos := 0;
end;

function TLzavDecompressionStream.Read(var Buffer; Count: Longint): Longint;
var
  BytesFromBuffer: Integer;
  DestPtr: PByte;
begin
  Result := 0;
  DestPtr := @Buffer;

  while (Count > 0) and not FEndOfStream do
  begin
    if FBufferPos >= FBufferSize then
      LoadNextBlock;

    if FBufferPos >= FBufferSize then
      Break;

    BytesFromBuffer := Min(Count, FBufferSize - FBufferPos);
    Move(FBuffer[FBufferPos], DestPtr^, BytesFromBuffer);

    Inc(FBufferPos, BytesFromBuffer);
    Inc(DestPtr, BytesFromBuffer);
    Dec(Count, BytesFromBuffer);
    Inc(Result, BytesFromBuffer);
  end;
end;

function TLzavDecompressionStream.Write(const Buffer; Count: Longint): Longint;
begin
  raise Exception.Create('TLzavDecompressionStream is read-only');
end;

function TLzavDecompressionStream.Seek(const Offset: Int64;
  Origin: TSeekOrigin): Int64;
begin
  raise Exception.Create('TLzavDecompressionStream does not support seeking');
end;

function TLzavDecompressionStream.GetSize: Int64;
begin
  Result := -1;
end;

end.
