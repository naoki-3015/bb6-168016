(* ================================================================= *)
(* Phase 63 (tail): the r18 = 4 closing (TOP64_4). *)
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
               Grind32a Grind32ab Grind32h.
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

Lemma TOP64_4 : forall beta, 2 <= beta ->
  hsteps (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 1 2439552173
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [2439552173; 1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    1714721272 2439552172 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64h.
    apply (sTUP [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 2439552173
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S64h0 | lia]. }
  apply (hsteps_trans _ (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    1714721271 1 2439552172 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64a. rewrite NUM64b.
    apply (hGRIND_even 1219776084 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           1714721271 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S64g1 | exact S64g2]. }
  apply (hsteps_trans _ (HB [2439552173; 1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64i'. rewrite NUM64j'. rewrite NUM64b.
    apply (hsteps_step _ (HB [S (S (2439552173 - 1 - 1)); S (1714721272 - 1); 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [2439552173; 1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3 beta); lia.
Qed.

Print Assumptions TOP64_4.
