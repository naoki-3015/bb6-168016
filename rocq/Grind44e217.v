Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 294). *)
Lemma NUM76X1120 : 90603298 = 90603299 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
