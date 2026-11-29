(* ================================================================= *)
(* Phase 68 (tail): the TOP22 front (TOP68_TO_TOP22). *)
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
               Grind35a Grind35ab Grind35h
               Grind36a Grind36h Grind36j.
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
(* TOP68_TO_TOP22: the TOP21 state at (2j, 2) reaches TOP21 at     *)
(* the pair (2 * (j - 23522070581), 2).  The front is the Phase 67   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM67h (23522070578 = 23522070579 - 1, inherited from           *)
(* Grind35a.v), the hGRIND_even 11761035287 step rewrites the goal   *)
(* by NUM67a / NUM67b, and the TUP2_1 step rewrites via NUM67i' /  *)
(* NUM67b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S67h0 / S67g1 / S67g2 / S68a1,     *)
(* never by lia on the 23522M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP68_TO_TOP22 : forall j beta, 23522070582 <= j -> 2 <= beta ->
  hsteps (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 1 52629703875
            ((2 * (j - 23522070581), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 23522070582; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 23522070581).
  { assert (E : 23522070581 = 23522070582 - 1)
      by (exact S68f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 23522070578 + 2 * (j - 23522070581)).
  { assert (E1 : 23522070581 = S (S (S 23522070578)))
      by (exact S68f2).
    assert (E2 : 23522070582 = S (S (S (S 23522070578))))
      by (exact S68f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965
    23522070578 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67h.
    apply (sTUP [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 23522070579 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S67h0 | lia]. }
  apply (hsteps_trans _ (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    13187741964 1 23522070578 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67a. rewrite NUM67b.
    apply (hGRIND_even 11761035287 [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
           13187741964 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S67g1 | exact S67g2]. }
  apply (hsteps_trans _ (HC [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67i'. rewrite NUM67b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741964
           23522070577 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    0 3 2 (repeat (1, 2) 23522070578
     ++ ((2 * (j - 23522070581), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 23522070578 (2 * (j - 23522070581))
           [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S68a1 | lia]. }
  apply (CASCADE68 ((2 * (j - 23522070581), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP68_TO_TOP22.
