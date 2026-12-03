import Collatz.CycleMinDefs

/-! Satz 151, Block 4: Abstieg für alle Zahlen in `[262144, 327680)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk4_0 : dscChk 262144 4096 = true := by decide +kernel
theorem dk4_1 : dscChk 266240 4096 = true := by decide +kernel
theorem dk4_2 : dscChk 270336 4096 = true := by decide +kernel
theorem dk4_3 : dscChk 274432 4096 = true := by decide +kernel
theorem dk4_4 : dscChk 278528 4096 = true := by decide +kernel
theorem dk4_5 : dscChk 282624 4096 = true := by decide +kernel
theorem dk4_6 : dscChk 286720 4096 = true := by decide +kernel
theorem dk4_7 : dscChk 290816 4096 = true := by decide +kernel
theorem dk4_8 : dscChk 294912 4096 = true := by decide +kernel
theorem dk4_9 : dscChk 299008 4096 = true := by decide +kernel
theorem dk4_10 : dscChk 303104 4096 = true := by decide +kernel
theorem dk4_11 : dscChk 307200 4096 = true := by decide +kernel
theorem dk4_12 : dscChk 311296 4096 = true := by decide +kernel
theorem dk4_13 : dscChk 315392 4096 = true := by decide +kernel
theorem dk4_14 : dscChk 319488 4096 = true := by decide +kernel
theorem dk4_15 : dscChk 323584 4096 = true := by decide +kernel

theorem dkc4_0 : dscChk 262144 4096 = true := dk4_0
theorem dkc4_1 : dscChk 262144 8192 = true :=
  dscChk_append (a := 262144) 4096 4096 dkc4_0 dk4_1
theorem dkc4_2 : dscChk 262144 12288 = true :=
  dscChk_append (a := 262144) 8192 4096 dkc4_1 dk4_2
theorem dkc4_3 : dscChk 262144 16384 = true :=
  dscChk_append (a := 262144) 12288 4096 dkc4_2 dk4_3
theorem dkc4_4 : dscChk 262144 20480 = true :=
  dscChk_append (a := 262144) 16384 4096 dkc4_3 dk4_4
theorem dkc4_5 : dscChk 262144 24576 = true :=
  dscChk_append (a := 262144) 20480 4096 dkc4_4 dk4_5
theorem dkc4_6 : dscChk 262144 28672 = true :=
  dscChk_append (a := 262144) 24576 4096 dkc4_5 dk4_6
theorem dkc4_7 : dscChk 262144 32768 = true :=
  dscChk_append (a := 262144) 28672 4096 dkc4_6 dk4_7
theorem dkc4_8 : dscChk 262144 36864 = true :=
  dscChk_append (a := 262144) 32768 4096 dkc4_7 dk4_8
theorem dkc4_9 : dscChk 262144 40960 = true :=
  dscChk_append (a := 262144) 36864 4096 dkc4_8 dk4_9
theorem dkc4_10 : dscChk 262144 45056 = true :=
  dscChk_append (a := 262144) 40960 4096 dkc4_9 dk4_10
theorem dkc4_11 : dscChk 262144 49152 = true :=
  dscChk_append (a := 262144) 45056 4096 dkc4_10 dk4_11
theorem dkc4_12 : dscChk 262144 53248 = true :=
  dscChk_append (a := 262144) 49152 4096 dkc4_11 dk4_12
theorem dkc4_13 : dscChk 262144 57344 = true :=
  dscChk_append (a := 262144) 53248 4096 dkc4_12 dk4_13
theorem dkc4_14 : dscChk 262144 61440 = true :=
  dscChk_append (a := 262144) 57344 4096 dkc4_13 dk4_14
theorem dkc4_15 : dscChk 262144 65536 = true :=
  dscChk_append (a := 262144) 61440 4096 dkc4_14 dk4_15

/-- Block 4 vollständig. -/
theorem dkBlock4 : dscChk 262144 65536 = true := dkc4_15

end Collatz
