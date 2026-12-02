Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 326). *)
Lemma NUM76X802 : 49603190 = 49603191 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
