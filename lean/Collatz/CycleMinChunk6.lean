import Collatz.CycleMinDefs

/-! Satz 151, Block 6: Abstieg für alle Zahlen in `[393216, 458752)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk6_0 : dscChk 393216 4096 = true := by decide +kernel
theorem dk6_1 : dscChk 397312 4096 = true := by decide +kernel
theorem dk6_2 : dscChk 401408 4096 = true := by decide +kernel
theorem dk6_3 : dscChk 405504 4096 = true := by decide +kernel
theorem dk6_4 : dscChk 409600 4096 = true := by decide +kernel
theorem dk6_5 : dscChk 413696 4096 = true := by decide +kernel
theorem dk6_6 : dscChk 417792 4096 = true := by decide +kernel
theorem dk6_7 : dscChk 421888 4096 = true := by decide +kernel
theorem dk6_8 : dscChk 425984 4096 = true := by decide +kernel
theorem dk6_9 : dscChk 430080 4096 = true := by decide +kernel
theorem dk6_10 : dscChk 434176 4096 = true := by decide +kernel
theorem dk6_11 : dscChk 438272 4096 = true := by decide +kernel
theorem dk6_12 : dscChk 442368 4096 = true := by decide +kernel
theorem dk6_13 : dscChk 446464 4096 = true := by decide +kernel
theorem dk6_14 : dscChk 450560 4096 = true := by decide +kernel
theorem dk6_15 : dscChk 454656 4096 = true := by decide +kernel

theorem dkc6_0 : dscChk 393216 4096 = true := dk6_0
theorem dkc6_1 : dscChk 393216 8192 = true :=
  dscChk_append (a := 393216) 4096 4096 dkc6_0 dk6_1
theorem dkc6_2 : dscChk 393216 12288 = true :=
  dscChk_append (a := 393216) 8192 4096 dkc6_1 dk6_2
theorem dkc6_3 : dscChk 393216 16384 = true :=
  dscChk_append (a := 393216) 12288 4096 dkc6_2 dk6_3
theorem dkc6_4 : dscChk 393216 20480 = true :=
  dscChk_append (a := 393216) 16384 4096 dkc6_3 dk6_4
theorem dkc6_5 : dscChk 393216 24576 = true :=
  dscChk_append (a := 393216) 20480 4096 dkc6_4 dk6_5
theorem dkc6_6 : dscChk 393216 28672 = true :=
  dscChk_append (a := 393216) 24576 4096 dkc6_5 dk6_6
theorem dkc6_7 : dscChk 393216 32768 = true :=
  dscChk_append (a := 393216) 28672 4096 dkc6_6 dk6_7
theorem dkc6_8 : dscChk 393216 36864 = true :=
  dscChk_append (a := 393216) 32768 4096 dkc6_7 dk6_8
theorem dkc6_9 : dscChk 393216 40960 = true :=
  dscChk_append (a := 393216) 36864 4096 dkc6_8 dk6_9
theorem dkc6_10 : dscChk 393216 45056 = true :=
  dscChk_append (a := 393216) 40960 4096 dkc6_9 dk6_10
theorem dkc6_11 : dscChk 393216 49152 = true :=
  dscChk_append (a := 393216) 45056 4096 dkc6_10 dk6_11
theorem dkc6_12 : dscChk 393216 53248 = true :=
  dscChk_append (a := 393216) 49152 4096 dkc6_11 dk6_12
theorem dkc6_13 : dscChk 393216 57344 = true :=
  dscChk_append (a := 393216) 53248 4096 dkc6_12 dk6_13
theorem dkc6_14 : dscChk 393216 61440 = true :=
  dscChk_append (a := 393216) 57344 4096 dkc6_13 dk6_14
theorem dkc6_15 : dscChk 393216 65536 = true :=
  dscChk_append (a := 393216) 61440 4096 dkc6_14 dk6_15

/-- Block 6 vollständig. -/
theorem dkBlock6 : dscChk 393216 65536 = true := dkc6_15

end Collatz
