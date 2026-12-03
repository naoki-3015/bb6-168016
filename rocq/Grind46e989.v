Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 905). *)
Lemma NUM78X3474 : 87838668 = 2 * 43919332 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
