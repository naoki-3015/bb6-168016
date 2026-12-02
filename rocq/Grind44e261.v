Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 333). *)
Lemma NUM76X813 : 42614561 = S (S 42614559).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
