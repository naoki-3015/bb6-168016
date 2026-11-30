Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 178). *)
Lemma NUM72X201 : 206783967 = 206783969 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
