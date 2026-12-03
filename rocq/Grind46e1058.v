Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 968). *)
Lemma NUM78X1427 : 66454012 = 2 * 33227002 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
