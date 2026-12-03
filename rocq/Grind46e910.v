Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 834). *)
Lemma NUM78X4164 : 129317144 = 2 * 64658570 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
