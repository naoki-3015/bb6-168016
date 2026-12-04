Require Import Arith Lia.
Require Import Grind47h.
Lemma P79s7 : 1116888079009 + 1 <= 1436775402620.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
