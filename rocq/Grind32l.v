(* ================================================================= *)
(* Phase 63 (tail): the TOP18 front (TOP64_TO_TOP18). *)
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
               Grind31a Grind31ab Grind31h
               Grind32a Grind32h Grind32j.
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

(* ----------------------------------------------------------------- *)
(* TOP64_TO_TOP18: the TOP17 state at (2j, 2) reaches TOP17 at     *)
(* the pair (2 * (j - 1191297121), 2).  The front is the Phase 63   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM63h (1191297118 = 1191297119 - 1, inherited from           *)
(* Grind31a.v), the hGRIND_even 595648557 step rewrites the goal   *)
(* by NUM63a / NUM63b, and the TUP2_1 step rewrites via NUM63i' /  *)
(* NUM63b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S63h0 / S63g1 / S63g2 / S64a1,     *)
(* never by lia on the 1191M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP64_TO_TOP18 : forall j beta, 1191297122 <= j -> 2 <= beta ->
  hsteps (HB [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 842094153 1 1191297119
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 1 2439552173
            ((2 * (j - 1191297121), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 1191297122; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 1191297121).
  { assert (E : 1191297121 = 1191297122 - 1)
      by (exact S64f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 1191297118 + 2 * (j - 1191297121)).
  { assert (E1 : 1191297121 = S (S (S 1191297118)))
      by (exact S64f2).
    assert (E2 : 1191297122 = S (S (S (S 1191297118))))
      by (exact S64f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 842094153
    1191297118 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM63h.
    apply (sTUP [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 842094153 1191297119 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S63h0 | lia]. }
  apply (hsteps_trans _ (HB [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0]
    842094152 1 1191297118 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM63a. rewrite NUM63b.
    apply (hGRIND_even 595648557 [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0]
           842094152 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S63g1 | exact S63g2]. }
  apply (hsteps_trans _ (HC [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 1191297118 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM63i'. rewrite NUM63b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 842094152
           (1191297118 - 1) (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 1191297118 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 1191297118
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 1191297118 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 1191297118
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0]
    0 3 2 (repeat (1, 2) 1191297118
     ++ ((2 * (j - 1191297121), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 1191297118 (2 * (j - 1191297121))
           [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S64a1 | lia]. }
  apply (CASCADE64 ((2 * (j - 1191297121), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP64_TO_TOP18.
