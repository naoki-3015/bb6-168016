Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 293). *)
Lemma NUM76X1130 : 90603300 = S 90603299.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
