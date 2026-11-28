(* ================================================================= *)
(* Phase 63 (tail): the r18 = 2 closing (TOP64_2). *)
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
               Grind32a.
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

Lemma TOP64_2 : forall beta, 2 <= beta ->
  hsteps (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 1 2439552173
            ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [1714721273; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
            (2439552174 + (beta - 1)) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HB [1714721273; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552174 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM64e'. rewrite NUM64f'. rewrite NUM64g.
    apply (sTRANS2_1 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272
           (2439552173 - 1) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  apply (CASCADE_POPFIN [1714721273; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 2439552174 beta); lia.
Qed.

Print Assumptions TOP64_2.
