Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 265). *)
Lemma NUM72X272 : 45147278 = S 45147277.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
