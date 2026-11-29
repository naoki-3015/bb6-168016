(* ================================================================= *)
(* Phase 69 (tail): the r23 = 6 closing (TOP69_6). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind37a Grind37ab Grind37h.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma TOP69_6 : forall beta, 2 <= beta ->
  hsteps (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 1 105259407755
            ((6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
            (beta + 4) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
    54204527085 105259407754 2
    ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69h.
    apply (sTUP [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 105259407755
           6 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S69h0 | lia]. }
  apply (hsteps_trans _ (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
    54204527084 1 105259407754 ((2, 2) :: (4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69a. rewrite NUM69b.
    apply (hGRIND_even 52629703875 [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
           54204527084 ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S69g1 | exact S69g2]. }
  apply (hsteps_trans _ (HC [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 1 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69i'. rewrite NUM69b.
    assert (E : ((4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527084
           105259407753 4 ((1, 1) :: repeat (1, 2) (beta - 1)) 1); lia. }
  apply (hsteps_trans _ (HB [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 1 4
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754
           ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HB [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 5 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69e'.
    apply (sTRANS2_1 [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
           105259407754 3 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (beta + 4) with (5 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 5 beta); lia.
Qed.

Print Assumptions TOP69_6.
