Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 126). *)
Lemma NUM76X380 : 1979593638 = 1979593640 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
