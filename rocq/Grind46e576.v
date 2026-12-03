Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 533). *)
Lemma NUM78X856 : 732351924 = 732351926 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
