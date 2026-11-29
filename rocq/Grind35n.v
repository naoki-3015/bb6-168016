(* ================================================================= *)
(* Phase 67 (tail): the r21 = 4 closing (TOP67_4). *)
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
               Grind35a Grind35ab Grind35h.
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

Lemma TOP67_4 : forall beta, 2 <= beta ->
  hsteps (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    13187741965 23522070578 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67h.
    apply (sTUP [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 23522070579
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S67h0 | lia]. }
  apply (hsteps_trans _ (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    13187741964 1 23522070578 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67a. rewrite NUM67b.
    apply (hGRIND_even 11761035287 [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
           13187741964 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S67g1 | exact S67g2]. }
  apply (hsteps_trans _ (HB [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67i'. rewrite NUM67j'. rewrite NUM67b.
    apply (hsteps_step _ (HB [S (S 23522070577); S 13187741964; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3 beta); lia.
Qed.

Print Assumptions TOP67_4.
