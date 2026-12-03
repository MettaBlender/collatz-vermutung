import Collatz.CycleMinDefs

/-! Satz 151, Block 8: Abstieg für alle Zahlen in `[524288, 589824)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk8_0 : dscChk 524288 4096 = true := by decide +kernel
theorem dk8_1 : dscChk 528384 4096 = true := by decide +kernel
theorem dk8_2 : dscChk 532480 4096 = true := by decide +kernel
theorem dk8_3 : dscChk 536576 4096 = true := by decide +kernel
theorem dk8_4 : dscChk 540672 4096 = true := by decide +kernel
theorem dk8_5 : dscChk 544768 4096 = true := by decide +kernel
theorem dk8_6 : dscChk 548864 4096 = true := by decide +kernel
theorem dk8_7 : dscChk 552960 4096 = true := by decide +kernel
theorem dk8_8 : dscChk 557056 4096 = true := by decide +kernel
theorem dk8_9 : dscChk 561152 4096 = true := by decide +kernel
theorem dk8_10 : dscChk 565248 4096 = true := by decide +kernel
theorem dk8_11 : dscChk 569344 4096 = true := by decide +kernel
theorem dk8_12 : dscChk 573440 4096 = true := by decide +kernel
theorem dk8_13 : dscChk 577536 4096 = true := by decide +kernel
theorem dk8_14 : dscChk 581632 4096 = true := by decide +kernel
theorem dk8_15 : dscChk 585728 4096 = true := by decide +kernel

theorem dkc8_0 : dscChk 524288 4096 = true := dk8_0
theorem dkc8_1 : dscChk 524288 8192 = true :=
  dscChk_append (a := 524288) 4096 4096 dkc8_0 dk8_1
theorem dkc8_2 : dscChk 524288 12288 = true :=
  dscChk_append (a := 524288) 8192 4096 dkc8_1 dk8_2
theorem dkc8_3 : dscChk 524288 16384 = true :=
  dscChk_append (a := 524288) 12288 4096 dkc8_2 dk8_3
theorem dkc8_4 : dscChk 524288 20480 = true :=
  dscChk_append (a := 524288) 16384 4096 dkc8_3 dk8_4
theorem dkc8_5 : dscChk 524288 24576 = true :=
  dscChk_append (a := 524288) 20480 4096 dkc8_4 dk8_5
theorem dkc8_6 : dscChk 524288 28672 = true :=
  dscChk_append (a := 524288) 24576 4096 dkc8_5 dk8_6
theorem dkc8_7 : dscChk 524288 32768 = true :=
  dscChk_append (a := 524288) 28672 4096 dkc8_6 dk8_7
theorem dkc8_8 : dscChk 524288 36864 = true :=
  dscChk_append (a := 524288) 32768 4096 dkc8_7 dk8_8
theorem dkc8_9 : dscChk 524288 40960 = true :=
  dscChk_append (a := 524288) 36864 4096 dkc8_8 dk8_9
theorem dkc8_10 : dscChk 524288 45056 = true :=
  dscChk_append (a := 524288) 40960 4096 dkc8_9 dk8_10
theorem dkc8_11 : dscChk 524288 49152 = true :=
  dscChk_append (a := 524288) 45056 4096 dkc8_10 dk8_11
theorem dkc8_12 : dscChk 524288 53248 = true :=
  dscChk_append (a := 524288) 49152 4096 dkc8_11 dk8_12
theorem dkc8_13 : dscChk 524288 57344 = true :=
  dscChk_append (a := 524288) 53248 4096 dkc8_12 dk8_13
theorem dkc8_14 : dscChk 524288 61440 = true :=
  dscChk_append (a := 524288) 57344 4096 dkc8_13 dk8_14
theorem dkc8_15 : dscChk 524288 65536 = true :=
  dscChk_append (a := 524288) 61440 4096 dkc8_14 dk8_15

/-- Block 8 vollständig. -/
theorem dkBlock8 : dscChk 524288 65536 = true := dkc8_15

end Collatz
