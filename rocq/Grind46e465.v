Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 433). *)
Lemma NUM78X1739 : 1317182536 = 2 * 79397485 + 1158387566.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
