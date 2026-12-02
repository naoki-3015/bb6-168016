Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 139). *)
Lemma NUM76X1142 : 1469595144 = S 1469595143.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
