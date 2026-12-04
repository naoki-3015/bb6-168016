(* ================================================================= *)
(* Phase 79: CASCADE79 segments CASCADE79d and the CASCADE79 assembly. *)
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
               Grind47 Grind47g1 Grind47g2 Grind47s.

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

Lemma CASCADE79d : forall w,
  hsteps (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 32839193990459 1 3 (repeat (1, 2) 77683979725724 ++ w) 1)
         (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451 (w) 1).
Proof.
  intro w.
  rewrite S79rd1.
  rewrite S79rd2.
  (* step 17: M pop12 (77683979725724,) *)
  apply (pop12 77683979725724 [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 32839193990459 3 (w) 1); exact S79rd3.
Qed.

Lemma CASCADE79 : forall w,
  hsteps (HC [53051626465216; 10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 0 3 2 (repeat (1, 2) 77683979725722 ++ w) 1)
         (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451 (w) 1).
Proof.
  intro w.
  apply (hsteps_trans _ (HB [241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 1436775402621 1 2233776158025 (repeat (1, 2) 10106216237377 ++ (32839193990460, 2) :: (1, 1) :: repeat (1, 2) 77683979725724 ++ w) 1)).
  { apply (CASCADE79a w). }
  apply (hsteps_trans _ (HB [241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 11542991639998 1 22446208632779 ((32839193990460, 2) :: (1, 1) :: repeat (1, 2) 77683979725724 ++ w) 1)).
  { apply (CASCADE79b w). }
  apply (hsteps_trans _ (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 32839193990459 1 3 (repeat (1, 2) 77683979725724 ++ w) 1)).
  { apply (CASCADE79c w). }
  apply (CASCADE79d w).
Qed.
