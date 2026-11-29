(* ================================================================= *)
(* Phase 67 (tail): the TOP21 closings, the residual core          *)
(* TAIL2_END22, TAIL2_END21_of67 and ESC_ERA_LAW_67.  Mirrors      *)
(* Grind34p.v at the TOP21 constants.                              *)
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
               Grind28p Grind28y Grind29a Grind29ab Grind29h Grind29l
               Grind29m Grind29n Grind29o Grind29p Grind32a Grind32ab
               Grind32h Grind32l Grind32m Grind32n Grind32o Grind32p
               Grind34a Grind34ab Grind34h Grind34l Grind34m Grind34n
               Grind34o Grind34p
               Grind35a Grind35ab Grind35h Grind35l Grind35m Grind35n
               Grind35o.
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

Lemma TOP67_BAND : forall j beta, 4 <= j -> j <= (23522070579 + 2) -> 2 <= beta ->
  hsteps (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    13187741965 23522070578 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67h.
    apply (sTUP [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 23522070579
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S67h0 | lia]. }
  apply (hsteps_trans _ (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
    13187741964 1 23522070578 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67a. rewrite NUM67b.
    apply (hGRIND_even 11761035287 [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
           13187741964 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S67g1 | exact S67g2]. }
  apply (hsteps_trans _ (HC [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM67i'. rewrite NUM67b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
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
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 23522070578 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH21 - 1: route via j <= (SH21 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM67k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM67e'.
    apply (sTRANS2_1 [13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5]
           23522070578 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END22: the strictly smaller residual core -- the totality  *)
(* of the TOP21 state for r21 = 2 * j, j >= 23522070582                *)
(* (r21 >= 47044141162), where the GRIND21 pair (r21 - 6, 2) at       *)
(* counter 23522070578 takes the DIPDESC boundary a twenty-second      *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END22 : Prop :=
  forall j beta, 23522070582 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END21_of67: TAIL2_END21, modulo TAIL2_END22.  The j-range *)
(* splits at r21 = 2 * (j - 11761035289): the three small cases           *)
(* and band 20 are proved above; j - 11761035289 >= 23522070582 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END21_of67 : TAIL2_END22 -> TAIL2_END21.
Proof.
  intros H20 j beta Hj Hb.
  pose proof (TOP67_TO_TOP21 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 23522070582 (j - 11761035289)) as [Hbig | Hsmall].
  - (* j21 = j - 11761035289 >= 23522070582: the core *)
    destruct (H20 (j - 11761035289) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 11761035289)) as [Hband | Htiny].
    + (* band 20: j21 = j - 11761035289, 4 <= j21 <= (SH21 + 2) *)
      exists [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5],
        (2 * (j - 11761035289) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 11761035289 <= (23522070579 + 2)).
      { rewrite NUM67m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP67_BAND (j - 11761035289) beta Hband Hj2 Hb)).
    + (* tiny: j21 = j - 11761035289 <= 3; j21 >= 1 since 4879104354 <= j *)
      destruct (Nat.eq_dec (j - 11761035289) 1) as [He | Hne].
      * (* r21 = 2 *)
        rewrite He in Htop.
        exists [13187741966; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5],
          (23522070580 + (beta - 1)).
        split; [rewrite NUM67n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP67_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 11761035289) 2) as [He | Hne'].
        -- (* r21 = 4 *)
           rewrite He in Htop.
           exists [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP67_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 11761035289) 3) as [He | Hne''].
           ++ (* r21 = 6 *)
              rewrite He in Htop.
              exists [23522070579; 13187741965; 3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP67_6 beta Hb)).
           ++ (* j21 = 0, contradicting 4879104354 <= j *)
              exfalso.
              assert (H0 : j - 11761035289 = 0) by lia.
              rewrite NUM67m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_67: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END22 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_67 : TAIL2_END22 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_66 (TAIL2_END21_of67 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP67_BAND.
Print Assumptions TAIL2_END21_of67.
Print Assumptions ESC_ERA_LAW_67.
