Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 206). *)
Lemma NUM76X958 : 302012835 = 2 * 19089030 + 263834775.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
