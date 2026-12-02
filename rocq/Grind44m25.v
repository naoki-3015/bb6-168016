Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s2320 : 263205885 + 1 <= 1685617848.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
