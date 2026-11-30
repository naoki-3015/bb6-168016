Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 188). *)
Lemma NUM72X714 : 194488186 = S 194488185.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
