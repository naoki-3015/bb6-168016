(* ================================================================= *)
(* Phase 79 (tail): the r33 = 4 closing (TOP79_4). *)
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
               Grind47a Grind47ab Grind47h.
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

Lemma TOP79_4 : forall beta, 2 <= beta ->
  hsteps (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [155367959451451; 110523173716183; 22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5]
    110523173716183 155367959451450 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM79h.
    apply (sTUP [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 155367959451451
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S79h0 | lia]. }
  apply (hsteps_trans _ (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5]
    110523173716182 1 155367959451450 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM79a. rewrite NUM79b.
    apply (hGRIND_even 77683979725723 [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5]
           110523173716182 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S79g1 | exact S79g2]. }
  apply (hsteps_trans _ (HB [155367959451451; 110523173716183; 22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM79i'. rewrite NUM79j'. rewrite NUM79b.
    apply (hsteps_step _ (HB [S (S 155367959451449); S 110523173716182; 22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [155367959451451; 110523173716183; 22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 3 beta); lia.
Qed.

Print Assumptions TOP79_4.
