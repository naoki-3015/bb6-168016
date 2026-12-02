Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 141). *)
Lemma NUM76X1134 : 1469595142 = 2 * 734797569 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
