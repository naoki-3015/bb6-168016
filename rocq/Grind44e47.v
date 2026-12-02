Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 140). *)
Lemma NUM76X1132 : 1469595142 = 1469595143 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
