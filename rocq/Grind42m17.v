Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s7038 : 618887821 + 2 <= 1522816570.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
