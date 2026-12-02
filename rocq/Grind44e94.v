Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 183). *)
Lemma NUM76X385 : 402043723 = 402043725 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
