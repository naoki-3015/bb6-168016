Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 142). *)
Lemma NUM76X1136 : 1469595142 = S 1469595141.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
