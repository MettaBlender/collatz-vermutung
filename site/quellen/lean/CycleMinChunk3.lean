import Collatz.CycleMinDefs

/-! Satz 151, Block 3: Abstieg für alle Zahlen in `[196608, 262144)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk3_0 : dscChk 196608 4096 = true := by decide +kernel
theorem dk3_1 : dscChk 200704 4096 = true := by decide +kernel
theorem dk3_2 : dscChk 204800 4096 = true := by decide +kernel
theorem dk3_3 : dscChk 208896 4096 = true := by decide +kernel
theorem dk3_4 : dscChk 212992 4096 = true := by decide +kernel
theorem dk3_5 : dscChk 217088 4096 = true := by decide +kernel
theorem dk3_6 : dscChk 221184 4096 = true := by decide +kernel
theorem dk3_7 : dscChk 225280 4096 = true := by decide +kernel
theorem dk3_8 : dscChk 229376 4096 = true := by decide +kernel
theorem dk3_9 : dscChk 233472 4096 = true := by decide +kernel
theorem dk3_10 : dscChk 237568 4096 = true := by decide +kernel
theorem dk3_11 : dscChk 241664 4096 = true := by decide +kernel
theorem dk3_12 : dscChk 245760 4096 = true := by decide +kernel
theorem dk3_13 : dscChk 249856 4096 = true := by decide +kernel
theorem dk3_14 : dscChk 253952 4096 = true := by decide +kernel
theorem dk3_15 : dscChk 258048 4096 = true := by decide +kernel

theorem dkc3_0 : dscChk 196608 4096 = true := dk3_0
theorem dkc3_1 : dscChk 196608 8192 = true :=
  dscChk_append (a := 196608) 4096 4096 dkc3_0 dk3_1
theorem dkc3_2 : dscChk 196608 12288 = true :=
  dscChk_append (a := 196608) 8192 4096 dkc3_1 dk3_2
theorem dkc3_3 : dscChk 196608 16384 = true :=
  dscChk_append (a := 196608) 12288 4096 dkc3_2 dk3_3
theorem dkc3_4 : dscChk 196608 20480 = true :=
  dscChk_append (a := 196608) 16384 4096 dkc3_3 dk3_4
theorem dkc3_5 : dscChk 196608 24576 = true :=
  dscChk_append (a := 196608) 20480 4096 dkc3_4 dk3_5
theorem dkc3_6 : dscChk 196608 28672 = true :=
  dscChk_append (a := 196608) 24576 4096 dkc3_5 dk3_6
theorem dkc3_7 : dscChk 196608 32768 = true :=
  dscChk_append (a := 196608) 28672 4096 dkc3_6 dk3_7
theorem dkc3_8 : dscChk 196608 36864 = true :=
  dscChk_append (a := 196608) 32768 4096 dkc3_7 dk3_8
theorem dkc3_9 : dscChk 196608 40960 = true :=
  dscChk_append (a := 196608) 36864 4096 dkc3_8 dk3_9
theorem dkc3_10 : dscChk 196608 45056 = true :=
  dscChk_append (a := 196608) 40960 4096 dkc3_9 dk3_10
theorem dkc3_11 : dscChk 196608 49152 = true :=
  dscChk_append (a := 196608) 45056 4096 dkc3_10 dk3_11
theorem dkc3_12 : dscChk 196608 53248 = true :=
  dscChk_append (a := 196608) 49152 4096 dkc3_11 dk3_12
theorem dkc3_13 : dscChk 196608 57344 = true :=
  dscChk_append (a := 196608) 53248 4096 dkc3_12 dk3_13
theorem dkc3_14 : dscChk 196608 61440 = true :=
  dscChk_append (a := 196608) 57344 4096 dkc3_13 dk3_14
theorem dkc3_15 : dscChk 196608 65536 = true :=
  dscChk_append (a := 196608) 61440 4096 dkc3_14 dk3_15

/-- Block 3 vollständig. -/
theorem dkBlock3 : dscChk 196608 65536 = true := dkc3_15

end Collatz
