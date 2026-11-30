Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 192). *)
Lemma NUM72X1154 : 184408054 = 184408055 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
