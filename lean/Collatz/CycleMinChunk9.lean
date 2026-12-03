import Collatz.CycleMinDefs

/-! Satz 151, Block 9: Abstieg für alle Zahlen in `[589824, 655360)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk9_0 : dscChk 589824 4096 = true := by decide +kernel
theorem dk9_1 : dscChk 593920 4096 = true := by decide +kernel
theorem dk9_2 : dscChk 598016 4096 = true := by decide +kernel
theorem dk9_3 : dscChk 602112 4096 = true := by decide +kernel
theorem dk9_4 : dscChk 606208 4096 = true := by decide +kernel
theorem dk9_5 : dscChk 610304 4096 = true := by decide +kernel
theorem dk9_6 : dscChk 614400 4096 = true := by decide +kernel
theorem dk9_7 : dscChk 618496 4096 = true := by decide +kernel
theorem dk9_8 : dscChk 622592 4096 = true := by decide +kernel
theorem dk9_9 : dscChk 626688 4096 = true := by decide +kernel
theorem dk9_10 : dscChk 630784 4096 = true := by decide +kernel
theorem dk9_11 : dscChk 634880 4096 = true := by decide +kernel
theorem dk9_12 : dscChk 638976 4096 = true := by decide +kernel
theorem dk9_13 : dscChk 643072 4096 = true := by decide +kernel
theorem dk9_14 : dscChk 647168 4096 = true := by decide +kernel
theorem dk9_15 : dscChk 651264 4096 = true := by decide +kernel

theorem dkc9_0 : dscChk 589824 4096 = true := dk9_0
theorem dkc9_1 : dscChk 589824 8192 = true :=
  dscChk_append (a := 589824) 4096 4096 dkc9_0 dk9_1
theorem dkc9_2 : dscChk 589824 12288 = true :=
  dscChk_append (a := 589824) 8192 4096 dkc9_1 dk9_2
theorem dkc9_3 : dscChk 589824 16384 = true :=
  dscChk_append (a := 589824) 12288 4096 dkc9_2 dk9_3
theorem dkc9_4 : dscChk 589824 20480 = true :=
  dscChk_append (a := 589824) 16384 4096 dkc9_3 dk9_4
theorem dkc9_5 : dscChk 589824 24576 = true :=
  dscChk_append (a := 589824) 20480 4096 dkc9_4 dk9_5
theorem dkc9_6 : dscChk 589824 28672 = true :=
  dscChk_append (a := 589824) 24576 4096 dkc9_5 dk9_6
theorem dkc9_7 : dscChk 589824 32768 = true :=
  dscChk_append (a := 589824) 28672 4096 dkc9_6 dk9_7
theorem dkc9_8 : dscChk 589824 36864 = true :=
  dscChk_append (a := 589824) 32768 4096 dkc9_7 dk9_8
theorem dkc9_9 : dscChk 589824 40960 = true :=
  dscChk_append (a := 589824) 36864 4096 dkc9_8 dk9_9
theorem dkc9_10 : dscChk 589824 45056 = true :=
  dscChk_append (a := 589824) 40960 4096 dkc9_9 dk9_10
theorem dkc9_11 : dscChk 589824 49152 = true :=
  dscChk_append (a := 589824) 45056 4096 dkc9_10 dk9_11
theorem dkc9_12 : dscChk 589824 53248 = true :=
  dscChk_append (a := 589824) 49152 4096 dkc9_11 dk9_12
theorem dkc9_13 : dscChk 589824 57344 = true :=
  dscChk_append (a := 589824) 53248 4096 dkc9_12 dk9_13
theorem dkc9_14 : dscChk 589824 61440 = true :=
  dscChk_append (a := 589824) 57344 4096 dkc9_13 dk9_14
theorem dkc9_15 : dscChk 589824 65536 = true :=
  dscChk_append (a := 589824) 61440 4096 dkc9_14 dk9_15

/-- Block 9 vollständig. -/
theorem dkBlock9 : dscChk 589824 65536 = true := dkc9_15

end Collatz
