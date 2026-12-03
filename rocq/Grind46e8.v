Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1004). *)
Lemma NUM78X1087 : 61234067 = 2 * 23618085 + 13997897.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
