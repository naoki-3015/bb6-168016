(* ================================================================= *)
(* Phase 67 (tail): the TOP21 front (TOP67_TO_TOP21). *)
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
               Grind34a Grind34ab Grind34h
               Grind35a Grind35h Grind35j.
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
(* TOP67_TO_TOP21: the TOP20 state at (2j, 2) reaches TOP20 at     *)
(* the pair (2 * (j - 11761035289), 2).  The front is the Phase 66   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM66h (11761035286 = 11761035287 - 1, inherited from           *)
(* Grind34a.v), the hGRIND_even 5880517641 step rewrites the goal   *)
(* by NUM66a / NUM66b, and the TUP2_1 step rewrites via NUM66i' /  *)
(* NUM66b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S66h0 / S66g1 / S66g2 / S67a1,     *)
(* never by lia on the 11761M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP67_TO_TOP21 : forall j beta, 11761035290 <= j -> 2 <= beta ->
  hsteps (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579
            ((2 * (j - 11761035289), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 11761035290; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 11761035289).
  { assert (E : 11761035289 = 11761035290 - 1)
      by (exact S67f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 11761035286 + 2 * (j - 11761035289)).
  { assert (E1 : 11761035289 = S (S (S 11761035286)))
      by (exact S67f2).
    assert (E2 : 11761035290 = S (S (S (S 11761035286))))
      by (exact S67f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644
    11761035286 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66h.
    apply (sTUP [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 11761035287 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S66h0 | lia]. }
  apply (hsteps_trans _ (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    6562513643 1 11761035286 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66a. rewrite NUM66b.
    apply (hGRIND_even 5880517641 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
           6562513643 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S66g1 | exact S66g2]. }
  apply (hsteps_trans _ (HC [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66i'. rewrite NUM66b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513643
           11761035285 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    0 3 2 (repeat (1, 2) 11761035286
     ++ ((2 * (j - 11761035289), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 11761035286 (2 * (j - 11761035289))
           [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S67a1 | lia]. }
  apply (CASCADE67 ((2 * (j - 11761035289), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP67_TO_TOP21.
