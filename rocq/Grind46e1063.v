Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 972). *)
Lemma NUM78X1426 : 66454007 = 2 * 33227002 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
