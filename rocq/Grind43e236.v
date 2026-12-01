Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 310). *)
Lemma NUM75X2362 : 202363610 = 2 * 101181801 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
