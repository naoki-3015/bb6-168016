(* ================================================================= *)
(* Phase 65 (tail): the TOP19 front (TOP65_TO_TOP19). *)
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
               Grind32a Grind32ab Grind32h
               Grind33a Grind33h Grind33j.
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
(* TOP65_TO_TOP19: the TOP18 state at (2j, 2) reaches TOP18 at     *)
(* the pair (2 * (j - 2439552175), 2).  The front is the Phase 65   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM64h (2439552172 = 2439552173 - 1, inherited from           *)
(* Grind32a.v), the hGRIND_even 1219776084 step rewrites the goal   *)
(* by NUM64a / NUM64b, and the TUP2_1 step rewrites via NUM64i' /  *)
(* NUM64b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S64h0 / S64g1 / S64g2 / S65a1,     *)
(* never by lia on the 1191M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP65_TO_TOP19 : forall j beta, 2439552176 <= j -> 2 <= beta ->
  hsteps (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 1 2439552173
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351
            ((2 * (j - 2439552175), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 2439552176; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 2439552175).
  { assert (E : 2439552175 = 2439552176 - 1)
      by (exact S65f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 2439552172 + 2 * (j - 2439552175)).
  { assert (E1 : 2439552175 = S (S (S 2439552172)))
      by (exact S65f2).
    assert (E2 : 2439552176 = S (S (S (S 2439552172))))
      by (exact S65f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272
    2439552172 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64h.
    apply (sTUP [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 2439552173 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S64h0 | lia]. }
  apply (hsteps_trans _ (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    1714721271 1 2439552172 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64a. rewrite NUM64b.
    apply (hGRIND_even 1219776084 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           1714721271 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S64g1 | exact S64g2]. }
  apply (hsteps_trans _ (HC [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552172 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64i'. rewrite NUM64b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721271
           (2439552172 - 1) (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552172 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552172
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552172 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552172
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    0 3 2 (repeat (1, 2) 2439552172
     ++ ((2 * (j - 2439552175), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 2439552172 (2 * (j - 2439552175))
           [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S65a1 | lia]. }
  apply (CASCADE65 ((2 * (j - 2439552175), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP65_TO_TOP19.
