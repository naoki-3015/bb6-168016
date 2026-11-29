Require Import List Arith Lia.
Require Import Grind38h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE70 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen70.py).   *)
Lemma E70ssaX : 105259407756 = 1048576 * 100383 + 203148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssaX : 203148 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssaX : 105259407756 / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssaX E70ssaX). Qed.
Lemma M70ssaX : 105259407756 mod 1048576 = 203148.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssaX E70ssaX). Qed.
Lemma E70ssaY : 105259407754 = 1048576 * 100383 + 203146.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssaY : 203146 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssaY : 105259407754 / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssaY E70ssaY). Qed.
Lemma M70ssaY : 105259407754 mod 1048576 = 203146.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssaY E70ssaY). Qed.
Lemma E70ssa : 203146 + 2 = 203148.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70ssa : 105259407756 = S (S 105259407754).
Proof.
  rewrite <- (ADD2S 105259407754).
  rewrite (Nat.div_mod_eq 105259407756 1048576) at 1.
  rewrite D70ssaX, M70ssaX.
  rewrite (Nat.div_mod_eq 105259407754 1048576).
  rewrite D70ssaY, M70ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E70ssa).
  reflexivity.
Qed.
Lemma REP70a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 105259407754 ++ w
  = (1, 1) :: repeat (1, 2) 105259407756 ++ w.
Proof. intro w. rewrite NUM70ssa. reflexivity. Qed.
Lemma NUM70ta1 : 54204527085 = S (S (S 54204527082)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ta2 : 20232815075 = S 20232815074.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ta3 : 54204527083 = S 54204527082.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E70ssbX : 20232815075 = 1048576 * 19295 + 541155.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssbX : 541155 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssbX : 20232815075 / 1048576 = 19295.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssbX E70ssbX). Qed.
Lemma M70ssbX : 20232815075 mod 1048576 = 541155.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssbX E70ssbX). Qed.
Lemma E70ssbY : 20232815073 = 1048576 * 19295 + 541153.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssbY : 541153 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssbY : 20232815073 / 1048576 = 19295.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssbY E70ssbY). Qed.
Lemma M70ssbY : 20232815073 mod 1048576 = 541153.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssbY E70ssbY). Qed.
Lemma E70ssb : 541153 + 2 = 541155.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70ssb : 20232815075 = S (S 20232815073).
Proof.
  rewrite <- (ADD2S 20232815073).
  rewrite (Nat.div_mod_eq 20232815075 1048576) at 1.
  rewrite D70ssbX, M70ssbX.
  rewrite (Nat.div_mod_eq 20232815073 1048576).
  rewrite D70ssbY, M70ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E70ssb).
  reflexivity.
Qed.
Lemma REP70b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20232815073 ++ w
  = (1, 1) :: repeat (1, 2) 20232815075 ++ w.
Proof. intro w. rewrite NUM70ssb. reflexivity. Qed.
Lemma NUM70tb1 : 10247151613 = S (S (S 10247151610)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tb2 : 2999815991 = S 2999815990.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tb3 : 10247151611 = S 10247151610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E70sscX : 2999815991 = 1048576 * 2860 + 888631.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sscX : 888631 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sscX : 2999815991 / 1048576 = 2860.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sscX E70sscX). Qed.
Lemma M70sscX : 2999815991 mod 1048576 = 888631.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sscX E70sscX). Qed.
Lemma E70sscY : 2999815989 = 1048576 * 2860 + 888629.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sscY : 888629 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sscY : 2999815989 / 1048576 = 2860.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sscY E70sscY). Qed.
Lemma M70sscY : 2999815989 mod 1048576 = 888629.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sscY E70sscY). Qed.
Lemma E70ssc : 888629 + 2 = 888631.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70ssc : 2999815991 = S (S 2999815989).
Proof.
  rewrite <- (ADD2S 2999815989).
  rewrite (Nat.div_mod_eq 2999815991 1048576) at 1.
  rewrite D70sscX, M70sscX.
  rewrite (Nat.div_mod_eq 2999815989 1048576).
  rewrite D70sscY, M70sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E70ssc).
  reflexivity.
Qed.
Lemma REP70c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2999815989 ++ w
  = (1, 1) :: repeat (1, 2) 2999815991 ++ w.
Proof. intro w. rewrite NUM70ssc. reflexivity. Qed.
Lemma NUM70tc1 : 1774085758 = S (S (S 1774085755)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tc2 : 269867176 = S 269867175.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tc3 : 1774085756 = S 1774085755.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E70ssdX : 269867176 = 1048576 * 257 + 383144.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssdX : 383144 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssdX : 269867176 / 1048576 = 257.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssdX E70ssdX). Qed.
Lemma M70ssdX : 269867176 mod 1048576 = 383144.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssdX E70ssdX). Qed.
Lemma E70ssdY : 269867174 = 1048576 * 257 + 383142.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70ssdY : 383142 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70ssdY : 269867174 / 1048576 = 257.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70ssdY E70ssdY). Qed.
Lemma M70ssdY : 269867174 mod 1048576 = 383142.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70ssdY E70ssdY). Qed.
Lemma E70ssd : 383142 + 2 = 383144.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70ssd : 269867176 = S (S 269867174).
Proof.
  rewrite <- (ADD2S 269867174).
  rewrite (Nat.div_mod_eq 269867176 1048576) at 1.
  rewrite D70ssdX, M70ssdX.
  rewrite (Nat.div_mod_eq 269867174 1048576).
  rewrite D70ssdY, M70ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E70ssd).
  reflexivity.
Qed.
Lemma REP70d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 269867174 ++ w
  = (1, 1) :: repeat (1, 2) 269867176 ++ w.
Proof. intro w. rewrite NUM70ssd. reflexivity. Qed.
Lemma NUM70td1 : 50857619 = S (S (S 50857616)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70td2 : 31286212 = S 31286211.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70td3 : 50857617 = S 50857616.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E70sseX : 590591974 = 1048576 * 563 + 243686.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sseX : 243686 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sseX : 590591974 / 1048576 = 563.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sseX E70sseX). Qed.
Lemma M70sseX : 590591974 mod 1048576 = 243686.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sseX E70sseX). Qed.
Lemma E70sseY : 590591972 = 1048576 * 563 + 243684.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sseY : 243684 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sseY : 590591972 / 1048576 = 563.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sseY E70sseY). Qed.
Lemma M70sseY : 590591972 mod 1048576 = 243684.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sseY E70sseY). Qed.
Lemma E70sse : 243684 + 2 = 243686.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70sse : 590591974 = S (S 590591972).
Proof.
  rewrite <- (ADD2S 590591972).
  rewrite (Nat.div_mod_eq 590591974 1048576) at 1.
  rewrite D70sseX, M70sseX.
  rewrite (Nat.div_mod_eq 590591972 1048576).
  rewrite D70sseY, M70sseY.
  rewrite <- Nat.add_assoc.
  rewrite (E70sse).
  reflexivity.
Qed.
Lemma REP70e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 590591972 ++ w
  = (1, 1) :: repeat (1, 2) 590591974 ++ w.
Proof. intro w. rewrite NUM70sse. reflexivity. Qed.
Lemma NUM70te1 : 301153388 = S (S (S 301153385)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70te2 : 4825395 = S 4825394.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70te3 : 301153386 = S 301153385.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssf : 4825395 = S (S 4825393).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4825393 ++ w
  = (1, 1) :: repeat (1, 2) 4825395 ++ w.
Proof. intro w. rewrite NUM70ssf. reflexivity. Qed.
Lemma NUM70tf1 : 735859 = S (S (S 735856)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tf2 : 399391 = S 399390.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tf3 : 735857 = S 735856.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssg : 10386652 = S (S 10386650).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10386650 ++ w
  = (1, 1) :: repeat (1, 2) 10386652 ++ w.
Proof. intro w. rewrite NUM70ssg. reflexivity. Qed.
Lemma NUM70tg1 : 5224786 = S (S (S 5224783)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tg2 : 20959 = S 20958.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tg3 : 5224784 = S 5224783.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssh : 205068 = S (S 205066).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 205066 ++ w
  = (1, 1) :: repeat (1, 2) 205068 ++ w.
Proof. intro w. rewrite NUM70ssh. reflexivity. Qed.
Lemma NUM70th1 : 103174 = S (S (S 103171)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70th2 : 13274 = S 13273.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70th3 : 103172 = S 103171.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssi : 410140 = S (S 410138).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 410138 ++ w
  = (1, 1) :: repeat (1, 2) 410140 ++ w.
Proof. intro w. rewrite NUM70ssi. reflexivity. Qed.
Lemma NUM70ti1 : 223973 = S (S (S 223970)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ti2 : 57851 = S 57850.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ti3 : 223971 = S 223970.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssj : 928552 = S (S 928550).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 928550 ++ w
  = (1, 1) :: repeat (1, 2) 928552 ++ w.
Proof. intro w. rewrite NUM70ssj. reflexivity. Qed.
Lemma NUM70tj1 : 525846 = S (S (S 525843)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tj2 : 66676 = S 66675.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tj3 : 525844 = S 525843.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssk : 20773308 = S (S 20773306).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20773306 ++ w
  = (1, 1) :: repeat (1, 2) 20773308 ++ w.
Proof. intro w. rewrite NUM70ssk. reflexivity. Qed.
Lemma NUM70tk1 : 12230447 = S (S (S 12230444)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tk2 : 1857107 = S 1857106.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tk3 : 12230445 = S 12230444.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssl : 1857107 = S (S 1857105).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1857105 ++ w
  = (1, 1) :: repeat (1, 2) 1857107 ++ w.
Proof. intro w. rewrite NUM70ssl. reflexivity. Qed.
Lemma NUM70tl1 : 1015373 = S (S (S 1015370)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tl2 : 344441 = S 344440.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tl3 : 1015371 = S 1015370.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssm : 344441 = S (S 344439).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 344439 ++ w
  = (1, 1) :: repeat (1, 2) 344441 ++ w.
Proof. intro w. rewrite NUM70ssm. reflexivity. Qed.
Lemma NUM70tm1 : 176230 = S (S (S 176227)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tm2 : 15912 = S 15911.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tm3 : 176228 = S 176227.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssn : 4040706 = S (S 4040704).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4040704 ++ w
  = (1, 1) :: repeat (1, 2) 4040706 ++ w.
Proof. intro w. rewrite NUM70ssn. reflexivity. Qed.
Lemma NUM70tn1 : 2545993 = S (S (S 2545990)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tn2 : 424758 = S 424757.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tn3 : 2545991 = S 2545990.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70sso : 424758 = S (S 424756).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 424756 ++ w
  = (1, 1) :: repeat (1, 2) 424758 ++ w.
Proof. intro w. rewrite NUM70sso. reflexivity. Qed.
Lemma NUM70to1 : 64087 = S (S (S 64084)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70to2 : 42835 = S 42834.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70to3 : 64085 = S 64084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E70sspX : 41981436 = 1048576 * 40 + 38396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sspX : 38396 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sspX : 41981436 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sspX E70sspX). Qed.
Lemma M70sspX : 41981436 mod 1048576 = 38396.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sspX E70sspX). Qed.
Lemma E70sspY : 41981434 = 1048576 * 40 + 38394.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70sspY : 38394 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70sspY : 41981434 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70sspY E70sspY). Qed.
Lemma M70sspY : 41981434 mod 1048576 = 38394.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70sspY E70sspY). Qed.
Lemma E70ssp : 38394 + 2 = 38396.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM70ssp : 41981436 = S (S 41981434).
Proof.
  rewrite <- (ADD2S 41981434).
  rewrite (Nat.div_mod_eq 41981436 1048576) at 1.
  rewrite D70sspX, M70sspX.
  rewrite (Nat.div_mod_eq 41981434 1048576).
  rewrite D70sspY, M70sspY.
  rewrite <- Nat.add_assoc.
  rewrite (E70ssp).
  reflexivity.
Qed.
Lemma REP70p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 41981434 ++ w
  = (1, 1) :: repeat (1, 2) 41981436 ++ w.
Proof. intro w. rewrite NUM70ssp. reflexivity. Qed.
Lemma NUM70tp1 : 30551198 = S (S (S 30551195)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tp2 : 4954312 = S 4954311.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tp3 : 30551196 = S 30551195.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssq : 4954312 = S (S 4954310).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4954310 ++ w
  = (1, 1) :: repeat (1, 2) 4954312 ++ w.
Proof. intro w. rewrite NUM70ssq. reflexivity. Qed.
Lemma NUM70tq1 : 467593 = S (S (S 467590)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tq2 : 5687 = S 5686.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tq3 : 467591 = S 467590.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssr : 10002696 = S (S 10002694).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10002694 ++ w
  = (1, 1) :: repeat (1, 2) 10002696 ++ w.
Proof. intro w. rewrite NUM70ssr. reflexivity. Qed.
Lemma NUM70tr1 : 5193624 = S (S (S 5193621)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tr2 : 122850 = S 122849.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tr3 : 5193622 = S 5193621.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70sss : 245704 = S (S 245702).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 245702 ++ w
  = (1, 1) :: repeat (1, 2) 245704 ++ w.
Proof. intro w. rewrite NUM70sss. reflexivity. Qed.
Lemma NUM70ts1 : 126487 = S (S (S 126484)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ts2 : 9477 = S 9476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ts3 : 126485 = S 126484.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70sst : 561024 = S (S 561022).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 561022 ++ w
  = (1, 1) :: repeat (1, 2) 561024 ++ w.
Proof. intro w. rewrite NUM70sst. reflexivity. Qed.
Lemma NUM70tt1 : 283624 = S (S (S 283621)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tt2 : 27413 = S 27412.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tt3 : 283622 = S 283621.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70ssu : 1122052 = S (S 1122050).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP70u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1122050 ++ w
  = (1, 1) :: repeat (1, 2) 1122052 ++ w.
Proof. intro w. rewrite NUM70ssu. reflexivity. Qed.
Lemma NUM70tu1 : 671253 = S (S (S 671250)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tu2 : 119697 = S 119696.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70tu3 : 671251 = S 671250.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
