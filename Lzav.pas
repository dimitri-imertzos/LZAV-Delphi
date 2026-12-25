unit Lzav;

{
  Pure Object Pascal port of LZAV 4.23 (https://github.com/avaneev/lzav).

  Produces byte-for-byte identical compressed streams to the C reference
  (lzav_compress / lzav_compress_default / lzav_compress_hi), and decodes
  stream formats 1 and 2 exactly like lzav_decompress / lzav_decompress_partial.

  No object files, no C runtime. Works with Delphi XE2+ (Win32/Win64) and
  Free Pascal (mode Delphi). Little-endian targets only (x86, x64, ARM).

  Original C code: Copyright (c) 2023-2025 Aleksey Vaneev, MIT license.
  Pascal port keeps the same MIT license terms.
}

{$IFDEF FPC}
  {$MODE DELPHI}
  {$GOTO ON}
{$ENDIF}
{$POINTERMATH ON}
{$Q-} // C unsigned arithmetic wraps; overflow checks must be off
{$R-}

// 64-bit target detection (Delphi: CPUX64/CPU64BITS, FPC: CPU64).
{$IF DEFINED(CPU64BITS) OR DEFINED(CPUX64) OR DEFINED(CPUARM64) OR DEFINED(CPU64)}
  {$DEFINE LZAV_ARCH64}
{$ELSE}
  {$DEFINE LZAV_PTR32}
{$IFEND}

interface

const
  LZAV_API_VER = $109;
  LZAV_VER_STR = '4.23';

  // Decompression error codes.
  LZAV_E_PARAMS = -1; // Incorrect function parameters.
  LZAV_E_SRCOOB = -2; // Source buffer OOB.
  LZAV_E_DSTOOB = -3; // Destination buffer OOB.
  LZAV_E_REFOOB = -4; // Back-reference OOB.
  LZAV_E_DSTLEN = -5; // Decompressed length mismatch.
  LZAV_E_UNKFMT = -6; // Unknown stream format.
  LZAV_E_PTROVR = -7; // Pointer overflow.

  // Compression algorithm parameters.
  LZAV_WIN_LEN = 1 shl 23;          // LZ77 window length, in bytes.
  LZAV_REF_LEN = 15 + 255 + 254;    // Max ref length, minus mref.
  LZAV_LIT_FIN = 6;                 // Number of literals required at finish.
  LZAV_OFS_MIN = 8;                 // Minimal reference offset to use.
  LZAV_OFS_TH1 = (1 shl 10) - 1;    // Reference offset threshold 1.
  LZAV_OFS_TH2 = (1 shl 18) - 1;    // Reference offset threshold 2.
  LZAV_FMT_CUR = 2;                 // Stream format written by the compressor.

function lzav_compress_bound(srcl: Integer): Integer;
function lzav_compress_bound_hi(srcl: Integer): Integer;

function lzav_compress(src, dst: Pointer; srcl, dstl: Integer;
  ext_buf: Pointer; ext_bufl: Integer): Integer;
function lzav_compress_default(src, dst: Pointer; srcl, dstl: Integer): Integer;
function lzav_compress_hi(src, dst: Pointer; srcl, dstl: Integer): Integer;

function lzav_decompress(src, dst: Pointer; srcl, dstl: Integer): Integer;
function lzav_decompress_partial(src, dst: Pointer; srcl, dstl: Integer): Integer;

implementation

type
  PLzU64 = ^UInt64;
  PLzU32 = ^Cardinal;
  PLzU16 = ^Word;

const
  OCSH: array[0..3] of Integer = (0, 0, 0, 3);
  OMASK: array[0..3] of Cardinal = (0, $FF, $FFFF, $FFFFFF);

{ ---------------------------------------------------------------------------
  Small helpers
  --------------------------------------------------------------------------- }

// Pointer difference as size_t (a >= b expected; wraps like C otherwise).
function PDiff(a, b: PByte): NativeUInt; inline;
begin
  Result := NativeUInt(a) - NativeUInt(b);
end;

// Arithmetic (sign-preserving) right shift, equal to C ">>" on intptr_t.
function SarNI(v: NativeInt; n: Integer): NativeInt; inline;
begin
  if v >= 0 then
    Result := NativeInt(NativeUInt(v) shr n)
  else
    Result := not NativeInt(NativeUInt(not v) shr n);
end;

{ ---------------------------------------------------------------------------
  Match length, forward. Returns number of matching leading bytes, not less
  than o (unless ml < o, then ml).
  --------------------------------------------------------------------------- }

function lzav_match_len(p1, p2: PByte; ml, o: NativeUInt): NativeUInt; inline;
var
  o2: NativeUInt;
  vd32: Cardinal;
{$IFDEF LZAV_ARCH64}
  vd: UInt64;
{$ENDIF}
begin
{$IFDEF LZAV_ARCH64}
  o2 := o + 7;
  while o2 < ml do
  begin
    vd := PLzU64(p1 + o)^ xor PLzU64(p2 + o)^;
    if vd <> 0 then
    begin
      // Index of lowest non-zero byte (little-endian), as in C fallback.
      Result := o + NativeUInt((((vd xor (vd - 1)) and
        UInt64($0101010101010100)) * UInt64($0101010101010101)) shr 56);
      Exit;
    end;
    Inc(o2, 8);
    Inc(o, 8);
  end;

  // At most 7 bytes left.
  if o + 3 < ml then
  begin
{$ELSE}
  o2 := o + 3;
  while o2 < ml do
  begin
{$ENDIF}
    vd32 := PLzU32(p1 + o)^ xor PLzU32(p2 + o)^;
    if vd32 <> 0 then
    begin
      Result := o + NativeUInt(Cardinal(((vd32 xor (vd32 - 1)) and
        Cardinal($01010100)) * Cardinal($01010101)) shr 24);
      Exit;
    end;
{$IFNDEF LZAV_ARCH64}
    Inc(o2, 4);
{$ENDIF}
    Inc(o, 4);
  end;

  // At most 3 bytes left.
  if o < ml then
  begin
    if p1[o] <> p2[o] then
      Exit(o);
    Inc(o);
    if o < ml then
    begin
      if p1[o] <> p2[o] then
        Exit(o);
      Inc(o);
      if o < ml then
        if p1[o] <> p2[o] then
          Exit(o);
    end;
  end;

  Result := ml;
end;

{ ---------------------------------------------------------------------------
  Match length, reverse direction. Number of matching bytes before p1/p2.
  --------------------------------------------------------------------------- }

function lzav_match_len_r(p1, p2: PByte; ml: NativeUInt): NativeUInt; inline;
var
  p1s, p1e: PByte;
  vd: Cardinal;
begin
  if ml = 0 then
    Exit(0);

  if p1[-1] <> p2[-1] then
    Exit(0);

  if ml <> 1 then
  begin
    p1s := p1;
    p1e := p1 - ml + 1;
    Dec(p1);
    Dec(p2);

    while p1 > p1e do
    begin
      vd := Cardinal(PLzU16(p1 - 2)^ xor PLzU16(p2 - 2)^);
      if vd <> 0 then
      begin
        Result := PDiff(p1s, p1) + NativeUInt(Ord((vd and $FF00) = 0));
        Exit;
      end;
      Dec(p1, 2);
      Dec(p2, 2);
    end;

    if (p1 + 1 > p1e) and (p1[-1] <> p2[-1]) then
      Exit(PDiff(p1s, p1));
  end;

  Result := ml;
end;

{ ---------------------------------------------------------------------------
  Block writer, stream format 2.
  NOTE: deliberately over-copies 8/16/32 literal bytes and writes 4-byte
  header words exactly as the C code does, so every byte matches.
  --------------------------------------------------------------------------- }

function lzav_write_blk_2(op: PByte; lc, rc, d: NativeUInt; ipa: PByte;
  var cbp: PByte; var csh: Integer; mref: NativeUInt): PByte; inline;
var
  cv, lcw, bt: NativeUInt;
  ov16: Word;
  ov: Cardinal;
begin
  // Offset carry to the previous block (csh may be zero).
  rc := rc + 1 - mref;
  cbp^ := cbp^ or Byte((d shl 8) shr csh);
  d := d shr csh;

  if lc <> 0 then
  begin
    // Literal block.
    cv := d shl 6;
    d := d shr 2;

    if lc < 9 then
    begin
      op^ := Byte(cv or lc);
      Move(ipa^, (op + 1)^, 8);
      Inc(op, lc + 1);
    end
    else if lc < 16 then
    begin
      op^ := Byte(cv or lc);
      Move(ipa^, (op + 1)^, 16);
      Inc(op, lc + 1);
    end
    else if lc < 33 then
    begin
      ov16 := Word(((lc - 16) shl 8) or (cv and $FF));
      PLzU16(op)^ := ov16;
      Move(ipa^, (op + 2)^, 16);
      Move((ipa + 16)^, (op + 18)^, 16);
      Inc(op, lc + 2);
    end
    else
    begin
      op[0] := Byte(cv);
      lcw := lc - 16;
      while lcw > 127 do
      begin
        op[1] := Byte($80 or lcw);
        lcw := lcw shr 7;
        Inc(op);
      end;
      op[1] := Byte(lcw);
      Inc(op, 2);
      Move(ipa^, op^, lc);
      Inc(op, lc);
    end;
  end;

  // Reference block.
  bt := 1 + NativeUInt(Ord(d > LZAV_OFS_TH1)) + NativeUInt(Ord(d > LZAV_OFS_TH2));
  ov := Cardinal((d shl 6) or (bt shl 4));
  Inc(op, bt);
  csh := OCSH[bt];
  cbp := op;

  if rc < 16 then
  begin
    ov := ov or Cardinal(rc);
    PLzU32(op - bt)^ := ov;
    Exit(op + 1);
  end;

  PLzU32(op - bt)^ := ov;

  if rc < 16 + 255 then
  begin
    op[1] := Byte(rc - 16);
    Exit(op + 2);
  end;

  op[1] := 255;
  op[2] := Byte(rc - 16 - 255);
  Result := op + 3;
end;

{ Finishing literal block(s), stream format 2. }

function lzav_write_fin_2(op: PByte; lc: NativeUInt; ipa: PByte): PByte; inline;
var
  lcw: NativeUInt;
begin
  lcw := lc;
  if lc > 15 then
  begin
    op^ := 0;
    Inc(op);
    Dec(lcw, 16);
    while lcw > 127 do
    begin
      op^ := Byte($80 or lcw);
      lcw := lcw shr 7;
      Inc(op);
    end;
  end;
  op^ := Byte(lcw);
  Inc(op);
  Move(ipa^, op^, lc);
  Result := op + lc;
end;

{ ---------------------------------------------------------------------------
  Bounds
  --------------------------------------------------------------------------- }

function lzav_compress_bound(srcl: Integer): Integer;
const
  k = 16 + 127 + 1;
var
  l2: Integer;
begin
  if srcl <= 0 then
    Exit(16);
  l2 := srcl div (k + 6);
  Result := (srcl - l2 * 6 + k - 1) div k * 2 - l2 + srcl + 16;
end;

function lzav_compress_bound_hi(srcl: Integer): Integer;
var
  l2: Integer;
begin
  if srcl <= 0 then
    Exit(16);
  l2 := srcl div (16 + 5);
  Result := (srcl - l2 * 5 + 15) div 16 * 2 - l2 + srcl + 16;
end;

{ ---------------------------------------------------------------------------
  Hash table helpers
  --------------------------------------------------------------------------- }

// Fills the table with the repeating 8-byte tuple (iv0, 0).
procedure lzav_ht_init(ht: PByte; htsize: NativeUInt; iv0: Cardinal);
var
  p, pe: PLzU32;
begin
  p := PLzU32(ht);
  pe := PLzU32(ht + htsize);
  while p <> pe do
  begin
    p[0] := iv0;
    p[1] := 0;
    Inc(p, 2);
  end;
end;

function lzav_hash(iw1, iw2: Cardinal; sh: Integer; hmask: Cardinal): Cardinal; inline;
var
  Seed1, hval: Cardinal;
begin
  Seed1 := Cardinal($243F6A88) xor iw1;
  hval := Cardinal($85A308D3) xor iw2;
  hval := hval * Seed1; // 32-bit wrap-around, low bits identical to C
  hval := hval shr sh;
  Result := hval and hmask;
end;

{ ---------------------------------------------------------------------------
  Default compressor
  --------------------------------------------------------------------------- }

function lzav_compress(src, dst: Pointer; srcl, dstl: Integer;
  ext_buf: Pointer; ext_bufl: Integer): Integer;
const
  mref = 6;
  mlen = LZAV_REF_LEN + mref;
var
  stack_buf: array[0..2047] of Cardinal; // On-stack hash-table.
  alloc_buf: Pointer;
  ht: PByte;
  htsize, htsize2, htsizem: NativeUInt;
  srcb, op, ip, ipe, ipet, ipa, cbp, wp: PByte;
  csh: Integer;
  mavg: NativeInt;
  iv0, iw1, hw1, ipo, hmask: Cardinal;
  iw2, ww2: Word;
  hp: PLzU32;
  wpo, d, ml, rc, lc, t: NativeUInt;
  found: Boolean;
begin
  if (srcl <= 0) or (src = nil) or (dst = nil) or (src = dst) or
    (dstl < lzav_compress_bound(srcl)) then
    Exit(0);

  srcb := PByte(src);
  op := PByte(dst);
  op^ := Byte((LZAV_FMT_CUR shl 4) or mref); // Prefix byte.
  Inc(op);

  if srcl < 16 then
  begin
    // Very short source data.
    op^ := Byte(srcl);
    Inc(op);
    Move(src^, op^, srcl);
    if srcl > LZAV_LIT_FIN - 1 then
      Exit(2 + srcl);
    FillChar((op + srcl)^, LZAV_LIT_FIN - srcl, 0);
    Exit(2 + LZAV_LIT_FIN);
  end;

  alloc_buf := nil;
  ht := @stack_buf[0];
  htsize := (1 shl 7) * SizeOf(Cardinal) * 4;

  if ext_buf = nil then
  begin
    while (htsize <> (1 shl 20)) and ((htsize shr 2) < NativeUInt(srcl)) do
      htsize := htsize shl 1;

    if htsize > SizeOf(stack_buf) then
    begin
      GetMem(alloc_buf, htsize);
      ht := PByte(alloc_buf);
    end;
  end
  else
  begin
    if ext_bufl > Integer(SizeOf(stack_buf)) then
    begin
      htsizem := NativeUInt(ext_bufl);
      ht := PByte(ext_buf);
    end
    else
      htsizem := SizeOf(stack_buf);

    while (htsize shr 2) < NativeUInt(srcl) do
    begin
      htsize2 := htsize shl 1;
      if htsize2 > htsizem then
        Break;
      htsize := htsize2;
    end;
  end;

  try
    // Each hash-table item: 2 tuples (4 initial match bytes; 32-bit offset).
    iv0 := PLzU32(src)^;
    lzav_ht_init(ht, htsize, iv0);

    hmask := Cardinal((htsize - 1) xor 15);
    ip := srcb;
    ipe := ip + srcl - LZAV_LIT_FIN;
    ipet := ipe - 15 + LZAV_LIT_FIN; // Hashing threshold, avoids I/O OOB.
    ipa := ip;

    cbp := op;
    csh := 0;
    mavg := 100 shl 17;

    while ip < ipet do
    begin
      iw1 := PLzU32(ip)^;
      iw2 := PLzU16(ip + 4)^;

      hp := PLzU32(ht + lzav_hash(iw1, iw2, 12, hmask));
      ipo := Cardinal(PDiff(ip, srcb));
      hw1 := hp[0];
      wpo := 0;

      // Find source data in hash-table tuples.
      found := False;
      if iw1 <> hw1 then
      begin
        if iw1 = hp[2] then
        begin
          wpo := hp[3];
          ww2 := PLzU16(srcb + wpo + 4)^;
          found := iw2 = ww2;
        end;
      end
      else
      begin
        wpo := hp[1];
        ww2 := PLzU16(srcb + wpo + 4)^;
        if iw2 = ww2 then
          found := True
        else if iw1 = hp[2] then
        begin
          wpo := hp[3];
          ww2 := PLzU16(srcb + wpo + 4)^;
          found := iw2 = ww2;
        end;
      end;

      if not found then
      begin
        // _no_match
        wp := ip;
        hp[2] := iw1;
        mavg := mavg - SarNI(mavg, 11);
        Inc(ip);
        hp[3] := ipo;

        if (mavg < (200 shl 10)) and (wp <> ipa) then // Speed-up threshold.
        begin
          Inc(ip, 1 + (ipo and 1));
          if mavg < (130 shl 10) then
          begin
            Inc(ip);
            if mavg < (100 shl 10) then
              ip := ip + (100 - SarNI(mavg, 10)); // Gradually fast.
          end;
        end;
        Continue;
      end;

      // Source data and hash-table entry matched.
      d := NativeUInt(ipo) - wpo;
      ml := PDiff(ipe, ip); // Keep LZAV_LIT_FIN literals on finish.

      t := d - NativeUInt(LZAV_OFS_MIN); // unsigned wrap, as in C
      if t > NativeUInt(LZAV_WIN_LEN - LZAV_OFS_MIN - 1) then
      begin
        // _d_oob
        Inc(ip);
        if d < LZAV_WIN_LEN then
          Continue;
        hp[NativeUInt(Ord(iw1 <> hw1)) * 2 + 1] := ipo;
        Continue;
      end;

      // Disallow reference copy overlap by using d as max match length.
      if ml > mlen then
        ml := mlen;
      if ml > d then
        ml := d;
      wp := srcb + wpo;

      rc := lzav_match_len(ip, wp, ml, mref);

      if iw1 = hw1 then // Replace tuple, or insert.
      begin
        // Only if not an adjacent replication (same-byte runs).
        if d <> rc then
          hp[1] := ipo;
      end
      else
      begin
        hp[2] := hw1;
        hp[3] := hp[1];
        hp[0] := iw1;
        hp[1] := ipo;
      end;

      // Update hash-table with 1 skipped position.
      iw1 := PLzU32(ip + 2)^;
      iw2 := PLzU16(ip + 6)^;
      hp := PLzU32(ht + lzav_hash(iw1, iw2, 12, hmask));
      Inc(ipo, 2);
      hp[2] := iw1;
      hp[3] := ipo;

      lc := PDiff(ip, ipa);

      if lc <> 0 then
      begin
        // Try to consume literals by finding a match at a back-position.
        ml := ml - rc;
        if ml > lc then
          ml := lc;
        if ml > wpo then
          ml := wpo;

        ml := lzav_match_len_r(ip, wp, ml);

        if ml <> 0 then
        begin
          Inc(rc, ml);
          Dec(ip, ml);
          Dec(lc, ml);
        end;
      end;

      op := lzav_write_blk_2(op, lc, rc, d, ipa, cbp, csh, mref);
      Inc(ip, rc);
      ipa := ip;
      mavg := mavg + SarNI(NativeInt(rc shl 17) - mavg, 10);
    end;

    op := lzav_write_fin_2(op, PDiff(ipe, ipa) + LZAV_LIT_FIN, ipa);
  finally
    if alloc_buf <> nil then
      FreeMem(alloc_buf);
  end;

  Result := Integer(PDiff(op, PByte(dst)));
end;

function lzav_compress_default(src, dst: Pointer; srcl, dstl: Integer): Integer;
begin
  Result := lzav_compress(src, dst, srcl, dstl, nil, 0);
end;

{ ---------------------------------------------------------------------------
  Higher-ratio compressor
  --------------------------------------------------------------------------- }

function lzav_est_blksize(lc, d: NativeUInt; csh: Integer): NativeUInt; inline;
var
  lb: NativeUInt;
begin
  lb := NativeUInt(Ord(lc <> 0));
  d := d shr csh;
  d := d shr (lb * 2);
  Result := lc + lb + NativeUInt(Ord(lc > 15)) + 2 +
    NativeUInt(Ord(d > LZAV_OFS_TH1)) + NativeUInt(Ord(d > LZAV_OFS_TH2));
end;

procedure lzav_ht_insert(hp: PLzU32; ti0: NativeUInt; mti: NativeUInt;
  iw1, ipo: Cardinal); inline;
begin
  if ti0 = 0 then
    ti0 := mti
  else
    ti0 := ti0 - 2;
  hp[ti0] := iw1;
  hp[ti0 + 1] := ipo;
  hp[mti + 3] := Cardinal(ti0);
end;

function lzav_compress_hi(src, dst: Pointer; srcl, dstl: Integer): Integer;
const
  mref = 5;
  mlen = LZAV_REF_LEN + mref;
  mti = 12; // Maximal tuple offset, inclusive.
var
  ht: PByte;
  htsize: NativeUInt;
  srcb, op, ip, ipe, ipet, ipa, cbp, pip, wp0, wp, ip1: PByte;
  csh, i: Integer;
  iw1, ww1, ipo, hmask: Cardinal;
  hp: PLzU32;
  prc, pd, ti0, ti, mle, rc, d, d0, ml, lc, wpo, plc, ov, pov, t: NativeUInt;
begin
  if (srcl <= 0) or (src = nil) or (dst = nil) or (src = dst) or
    (dstl < lzav_compress_bound_hi(srcl)) then
    Exit(0);

  srcb := PByte(src);
  op := PByte(dst);
  op^ := Byte((LZAV_FMT_CUR shl 4) or mref); // Prefix byte.
  Inc(op);

  if srcl < 16 then
  begin
    op^ := Byte(srcl);
    Inc(op);
    Move(src^, op^, srcl);
    if srcl > LZAV_LIT_FIN - 1 then
      Exit(2 + srcl);
    FillChar((op + srcl)^, LZAV_LIT_FIN - srcl, 0);
    Exit(2 + LZAV_LIT_FIN);
  end;

  htsize := (1 shl 7) * SizeOf(Cardinal) * 2 * 8;
  while (htsize <> (1 shl 23)) and ((htsize shr 2) < NativeUInt(srcl)) do
    htsize := htsize shl 1;

  GetMem(ht, htsize);
  try
    // Each item: 8 tuples (4 match bytes; 32-bit offset). The last value of
    // the last tuple is the head tuple offset (an even value).
    lzav_ht_init(ht, htsize, PLzU32(src)^);

    hmask := Cardinal((htsize - 1) xor 63);
    ip := srcb;
    ipe := ip + srcl - LZAV_LIT_FIN;
    ipet := ipe - 15 + LZAV_LIT_FIN;
    ipa := ip;

    cbp := op;
    csh := 0;

    prc := 0;
    pd := 0;
    pip := ip;

    while ip < ipet do
    begin
      iw1 := PLzU32(ip)^;

      hp := PLzU32(ht + lzav_hash(iw1, ip[4], 8, hmask));
      ipo := Cardinal(PDiff(ip, srcb));
      ti0 := hp[mti + 3]; // Head tuple offset.

      mle := PDiff(ipe, ip); // Match length bound.
      if mle > mlen then
        mle := mlen;

      rc := 1; // Best match length; 1 = not found.
      d := 0;  // Best reference offset.
      ti := ti0;

      // Match-finder over up to 7 previous positions.
      for i := 0 to 6 do
      begin
        wp0 := srcb + hp[ti + 1];
        ww1 := hp[ti];
        d0 := PDiff(ip, wp0);
        if ti = mti then
          ti := 0
        else
          ti := ti + 2;

        if iw1 = ww1 then
        begin
          if d0 > mle then
            ml := mle
          else
            ml := d0;
          ml := lzav_match_len(ip, wp0, ml, 4);
          if ml > rc then
          begin
            d := d0;
            rc := ml;
          end;
        end;
      end;

      if d <> rc then
        lzav_ht_insert(hp, ti0, mti, iw1, ipo);

      t := d - NativeUInt(LZAV_OFS_MIN); // unsigned wrap, as in C
      if (rc < mref + NativeUInt(Ord(d > LZAV_OFS_TH2))) or
        (t > NativeUInt(LZAV_WIN_LEN - LZAV_OFS_MIN - 1)) then
      begin
        Inc(ip);
        Continue;
      end;

      // Suitable match.
      wp := ip - d;
      ip1 := ip + 1;
      lc := PDiff(ip, ipa);

      if lc <> 0 then
      begin
        // Try to consume literals by back-matching.
        if d > mle then
          ml := mle
        else
          ml := d;
        ml := ml - rc;

        wpo := PDiff(wp, srcb);

        if ml > lc then
          ml := lc;
        if ml > wpo then
          ml := wpo;

        ml := lzav_match_len_r(ip, wp, ml);

        if ml <> 0 then
        begin
          Inc(rc, ml);
          Dec(ip, ml);
          Dec(lc, ml);
        end;
      end;

      if prc = 0 then
      begin
        // Save match for a later comparison.
        prc := rc;
        pd := d;
        pip := ip;
        ip := ip1;
        Continue;
      end;

      // Block overhead estimation vs. the previously found match.
      plc := PDiff(pip, ipa);
      ov := lzav_est_blksize(lc, d, csh);
      pov := lzav_est_blksize(plc, pd, csh);

      if prc * ov > rc * pov then
      begin
        op := lzav_write_blk_2(op, plc, prc, pd, ipa, cbp, csh, mref);
        ipa := pip + prc;

        if ipa > ip then
        begin
          prc := 0;
          if ipa > ip1 then
            ip := ipa
          else
            ip := ip1;
          Continue;
        end;

        // Winning previous match does not overlap the current one.
        prc := rc;
        pd := d;
        pip := ip;
        ip := ip1;
        Continue;
      end;

      op := lzav_write_blk_2(op, lc, rc, d, ipa, cbp, csh, mref);

      // Update hash-table with 1 skipped position.
      iw1 := PLzU32(ip + 4)^;
      hp := PLzU32(ht + lzav_hash(iw1, ip[8], 8, hmask));
      lzav_ht_insert(hp, hp[mti + 3], mti, iw1, Cardinal(PDiff(ip + 4, srcb)));

      Inc(ip, rc);
      prc := 0;
      ipa := ip;
    end;

    if prc <> 0 then
    begin
      op := lzav_write_blk_2(op, PDiff(pip, ipa), prc, pd, ipa, cbp, csh, mref);
      ipa := pip + prc;
    end;

    op := lzav_write_fin_2(op, PDiff(ipe, ipa) + LZAV_LIT_FIN, ipa);
  finally
    FreeMem(ht);
  end;

  Result := Integer(PDiff(op, PByte(dst)));
end;

{ ---------------------------------------------------------------------------
  Decompressor, stream format 2.
  pwl receives the number of bytes written (until error or end of buffer).
  --------------------------------------------------------------------------- }

function lzav_decompress_2(src, dst: Pointer; srcl, dstl: Integer;
  out pwl: Integer): Integer;
var
  ip, ipe, ipet, op, ope, opet, dstb, ipd, opcc: PByte;
  mref1, bh, cv, cc, bt, o, d, md, ncv: NativeUInt;
  bv: Cardinal;
  csh, bt8, sh: Integer;
  fast: Boolean;
begin
  dstb := PByte(dst);
  ip := PByte(src);
  ipe := ip + srcl;
  ipet := ipe - 6;    // Block header read threshold.
  op := dstb;
  ope := op + dstl;
  opet := ope - 63;   // Threshold for fast copy to destination.
  pwl := dstl;
  mref1 := NativeUInt(ip^ and 15) - 1; // Minimal ref length - 1.
  cv := 0;
  csh := 0;

  Inc(ip); // Beyond prefix byte.

  if ip >= ipet then
  begin
    pwl := Integer(PDiff(op, dstb));
    Exit(LZAV_E_SRCOOB);
  end;

  bh := ip^;

  while ip < ipet do
  begin
    if (bh and $30) = 0 then
    begin
      // Literal block.
      fast := False;
      ncv := bh shr 6; // Additional offset carry bits.
      Inc(ip);
      cc := bh and 15;

      if cc <> 0 then
      begin
        ipd := ip;
        ncv := ncv shl csh;
        Inc(ip, cc);
        Inc(csh, 2);
        cv := cv or ncv;

        if (op < opet) and (ipd < ipet - 16) then
        begin
          bh := ip^;
          Move(ipd^, op^, 16);
          Inc(op, cc);
          fast := True; // -> reference block follows, if not EOS
        end;
      end
      else
      begin
        bh := ip^;
        ncv := ncv shl csh;
        cc := bh and $7F;
        Inc(csh, 2);
        cv := cv or ncv;
        Inc(ip);

        if (bh and $80) <> 0 then
        begin
          sh := 7;
          repeat
            bh := ip^;
            Inc(ip);
            cc := cc or ((bh and $7F) shl sh);
            if sh = 28 then // No more than 4 additional bytes.
              Break;
            Inc(sh, 7);
          until (bh and $80) = 0;

          cc := cc and $7FFFFFFF; // For malformed data.
        end;

        Inc(cc, 16);
        ipd := ip;
        Inc(ip, cc);
        opcc := op + cc;

{$IFDEF LZAV_PTR32}
        if (ip < ipd) or (opcc < op) then
        begin
          pwl := Integer(PDiff(op, dstb));
          Exit(LZAV_E_PTROVR);
        end;
{$ENDIF}

        if (opcc < opet) and (ip < ipet - 64) then
        begin
          repeat
            Move(ipd^, op^, 16);
            Move((ipd + 16)^, (op + 16)^, 16);
            Move((ipd + 32)^, (op + 32)^, 16);
            Move((ipd + 48)^, (op + 48)^, 16);
            Inc(op, 64);
            Inc(ipd, 64);
          until op >= opcc;

          bh := ip^;
          op := opcc;
          fast := True; // -> reference block follows, if not EOS
        end;
      end;

      if not fast then
      begin
        opcc := op + cc;

        if (opcc > ope) and not (ip > ipe) then
        begin
          // _err_dstoob_lit
          Move(ipd^, op^, PDiff(ope, op));
          Exit(LZAV_E_DSTOOB);
        end;

        if (opcc <= ope) and (ip < ipe) then
        begin
          bh := ip^;
          Move(ipd^, op^, cc);
          op := opcc;
          Continue;
        end;

        if (opcc <= ope) and (ip = ipe) then
        begin
          Move(ipd^, op^, cc);
          op := opcc;
          Break;
        end;

        // _err_srcoob_lit
        cc := PDiff(ipe, ipd);
        if cc < PDiff(ope, op) then
        begin
          Move(ipd^, op^, cc);
          pwl := Integer(PDiff(op + cc, dstb));
        end
        else
          Move(ipd^, op^, PDiff(ope, op));
        Exit(LZAV_E_SRCOOB);
      end;
    end;

    // _refblk: reference block.
    bt := (bh shr 4) and 3;
    Inc(ip);
    bt8 := Integer(bt shl 3);

    bv := PLzU32(ip)^;
    Inc(ip, bt);

    o := bv and OMASK[bt];
    bv := bv shr bt8;

    // LZAV_SET_IPD_CV( ( bh >> 6 | o << 2 ) & 0x7FFFFF, o >> 21, ocsh[bt] )
    d := ((((bh shr 6) or (o shl 2)) and $7FFFFF) shl csh) or cv;
    csh := OCSH[bt];
    md := PDiff(op, dstb);
    cv := o shr 21;
    ipd := op - d;
    if d > md then
    begin
      pwl := Integer(PDiff(op, dstb));
      Exit(LZAV_E_REFOOB);
    end;

    cc := bh and 15;

    if cc <> 0 then // No additional length byte.
    begin
      cc := cc + mref1;
      bh := bv and $FF;

      if op < opet then
      begin
        if d > 15 then
        begin
          Move(ipd^, op^, 16);
          Move((ipd + 16)^, (op + 16)^, 4);
          Inc(op, cc);
          Continue;
        end;

        if d > 7 then
        begin
          Move(ipd^, op^, 8);
          Move((ipd + 8)^, (op + 8)^, 8);
          Inc(op, cc);
          Continue;
        end;

        if d > 3 then
        begin
          Move(ipd^, op^, 4);
          Move((ipd + 4)^, (op + 4)^, 4);
          Inc(op, cc);
          Continue;
        end;

        pwl := Integer(PDiff(op, dstb));
        Exit(LZAV_E_REFOOB);
      end;

      if cc > d then
      begin
        pwl := Integer(PDiff(op, dstb));
        Exit(LZAV_E_REFOOB);
      end;

      opcc := op + cc;
      if opcc > ope then
      begin
        // _err_dstoob_ref
        Move(ipd^, op^, PDiff(ope, op));
        Exit(LZAV_E_DSTOOB);
      end;

      Move(ipd^, op^, cc);
      op := opcc;
      Continue;
    end
    else
    begin
      bh := bv and $FF;
      Inc(ip);
      cc := 16 + mref1 + bh;

      if bh = 255 then
      begin
        cc := cc + ip^;
        Inc(ip);
      end;

      opcc := op + cc;
      bh := ip^;

      if (opcc < opet) and (d > 15) then
      begin
        repeat
          Move(ipd^, op^, 16);
          Move((ipd + 16)^, (op + 16)^, 16);
          Move((ipd + 32)^, (op + 32)^, 16);
          Move((ipd + 48)^, (op + 48)^, 16);
          Inc(op, 64);
          Inc(ipd, 64);
        until op >= opcc;

        op := opcc;
        Continue;
      end;

      if cc > d then
      begin
        pwl := Integer(PDiff(op, dstb));
        Exit(LZAV_E_REFOOB);
      end;

      if opcc > ope then
      begin
        // _err_dstoob_ref
        Move(ipd^, op^, PDiff(ope, op));
        Exit(LZAV_E_DSTOOB);
      end;

      Move(ipd^, op^, cc);
      op := opcc;
      Continue;
    end;
  end;

  if op <> ope then
  begin
    pwl := Integer(PDiff(op, dstb));
    Exit(LZAV_E_DSTLEN);
  end;

  Result := Integer(PDiff(op, dstb));
end;

{ ---------------------------------------------------------------------------
  Decompressor, stream format 1 (legacy).
  --------------------------------------------------------------------------- }

function lzav_decompress_1(src, dst: Pointer; srcl, dstl: Integer): Integer;
var
  ip, ipe, ipet, op, ope, opet, dstb, ipd: PByte;
  mref1, bh, cv, cc, d, md, l2, lb: NativeUInt;
  bv: Cardinal;
  bv16: Word;
  csh: Integer;
  goref: Boolean;
begin
  dstb := PByte(dst);
  ip := PByte(src);
  ipe := ip + srcl;
  ipet := ipe - 5;
  op := dstb;
  ope := op + dstl;
  opet := ope - 63;
  mref1 := NativeUInt(ip^ and 15) - 1;
  cv := 0;
  csh := 0;

  Inc(ip);

  if ip >= ipet then
    Exit(LZAV_E_SRCOOB);

  bh := ip^;

  while ip < ipet do
  begin
    if (bh and $30) = 0 then
    begin
      // Block type 0 (literals).
      goref := False;
      cv := bh shr 6;
      csh := 2;
      Inc(ip);
      cc := bh and 15;

      if cc <> 0 then
      begin
        ipd := ip;
        Inc(ip, cc);

        if (op < opet) and (ipd < ipe - 15 - 6) then
        begin
          bh := ip^;
          Move(ipd^, op^, 16);
          Inc(op, cc);
          goref := True;
        end;
      end
      else
      begin
        bv16 := PLzU16(ip)^;
        l2 := bv16 and $FF;
        cc := 16;
        Inc(ip);
        lb := NativeUInt(Ord(l2 = 255));
        cc := cc + l2 + ((NativeUInt(bv16) shr 8) and ($100 - lb));
        Inc(ip, lb);

        ipd := ip;
        Inc(ip, cc);

        if (op < opet) and (ipd < ipe - 63 - 1) then
        begin
          Move(ipd^, op^, 16);
          Move((ipd + 16)^, (op + 16)^, 16);
          Move((ipd + 32)^, (op + 32)^, 16);
          Move((ipd + 48)^, (op + 48)^, 16);

          if cc < 65 then
          begin
            bh := ip^;
            Inc(op, cc);
            Continue;
          end;

          Inc(ipd, 64);
          Inc(op, 64);
          Dec(cc, 64);
        end;
      end;

      if not goref then
      begin
        if ip < ipe then
          bh := ip^
        else if ip <> ipe then
          Exit(LZAV_E_SRCOOB);

        if op + cc > ope then
          Exit(LZAV_E_DSTOOB);

        while cc <> 0 do
        begin
          op^ := ipd^;
          Inc(ipd);
          Inc(op);
          Dec(cc);
        end;

        Continue;
      end;
    end;

    // _refblk
    cc := bh and 15;

    if (bh and 32) = 0 then // Block type 1.
    begin
      d := (((bh shr 6) or (NativeUInt(ip[1]) shl 2)) shl csh) or cv;
      csh := 0;
      md := PDiff(op, dstb);
      cv := 0;
      ipd := op - d;
      if d > md then
        Exit(LZAV_E_REFOOB);
      Inc(ip, 2);
      bh := ip^;
    end
    else if (bh and 16) = 0 then // Block type 2.
    begin
      bv16 := PLzU16(ip + 1)^;
      d := (((bh shr 6) or (NativeUInt(bv16) shl 2)) shl csh) or cv;
      csh := 0;
      md := PDiff(op, dstb);
      cv := 0;
      ipd := op - d;
      if d > md then
        Exit(LZAV_E_REFOOB);
      Inc(ip, 3);
      bh := ip^;
    end
    else // Block type 3.
    begin
      bv := PLzU32(ip + 1)^;
      d := ((NativeUInt(bv and $FFFFFF)) shl csh) or cv;
      csh := 2;
      md := PDiff(op, dstb);
      cv := bh shr 6;
      ipd := op - d;
      if d > md then
        Exit(LZAV_E_REFOOB);
      Inc(ip, 4);
      bh := bv shr 24;
    end;

    if cc <> 0 then
    begin
      cc := cc + mref1;
      if op < opet then
      begin
        Move(ipd^, op^, 16);                // memmove semantics, as C
        Move((ipd + 16)^, (op + 16)^, 4);
        Inc(op, cc);
        Continue;
      end;
    end
    else
    begin
      cc := 16 + mref1 + bh;
      Inc(ip);
      bh := ip^;

      if op < opet then
      begin
        Move(ipd^, op^, 16);
        Move((ipd + 16)^, (op + 16)^, 16);
        Move((ipd + 32)^, (op + 32)^, 16);
        Move((ipd + 48)^, (op + 48)^, 16);

        if cc < 65 then
        begin
          Inc(op, cc);
          Continue;
        end;

        Inc(ipd, 64);
        Inc(op, 64);
        Dec(cc, 64);
      end;
    end;

    if op + cc > ope then
      Exit(LZAV_E_DSTOOB);

    // Byte-wise copy: overlap (d < cc) must replicate as in LZ77.
    while cc <> 0 do
    begin
      op^ := ipd^;
      Inc(ipd);
      Inc(op);
      Dec(cc);
    end;
  end;

  if op <> ope then
    Exit(LZAV_E_DSTLEN);

  Result := Integer(PDiff(op, dstb));
end;

{ ---------------------------------------------------------------------------
  Public decompression API
  --------------------------------------------------------------------------- }

function lzav_decompress_partial(src, dst: Pointer; srcl, dstl: Integer): Integer;
var
  dl: Integer;
begin
  if (srcl <= 0) or (src = nil) or (dst = nil) or (src = dst) or (dstl <= 0) then
    Exit(0);

  dl := 0;
  if (PByte(src)^ shr 4) = 2 then
    lzav_decompress_2(src, dst, srcl, dstl, dl);

  Result := dl;
end;

function lzav_decompress(src, dst: Pointer; srcl, dstl: Integer): Integer;
var
  fmt, tmp: Integer;
begin
  if srcl < 0 then
    Exit(LZAV_E_PARAMS);

  if srcl = 0 then
  begin
    if dstl = 0 then
      Exit(0);
    Exit(LZAV_E_PARAMS);
  end;

  if (src = nil) or (dst = nil) or (src = dst) or (dstl <= 0) then
    Exit(LZAV_E_PARAMS);

  fmt := PByte(src)^ shr 4;

  if fmt = 2 then
    Exit(lzav_decompress_2(src, dst, srcl, dstl, tmp));

  if fmt = 1 then
    Exit(lzav_decompress_1(src, dst, srcl, dstl));

  Result := LZAV_E_UNKFMT;
end;

end.
