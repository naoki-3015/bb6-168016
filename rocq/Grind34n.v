(* ================================================================= *)
(* Phase 66 (tail): the r20 = 4 closing (TOP66_4). *)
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
               Grind34a Grind34ab Grind34h.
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

Lemma TOP66_4 : forall beta, 2 <= beta ->
  hsteps (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    6562513644 11761035286 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66h.
    apply (sTUP [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 11761035287
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S66h0 | lia]. }
  apply (hsteps_trans _ (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    6562513643 1 11761035286 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66a. rewrite NUM66b.
    apply (hGRIND_even 5880517641 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
           6562513643 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S66g1 | exact S66g2]. }
  apply (hsteps_trans _ (HB [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66i'. rewrite NUM66j'. rewrite NUM66b.
    apply (hsteps_step _ (HB [S (S 11761035285); S 6562513643; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 3 beta); lia.
Qed.

Print Assumptions TOP66_4.
