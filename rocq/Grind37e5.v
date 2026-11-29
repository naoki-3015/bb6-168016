Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 102). *)
Lemma NUM69X28 : 148658562 = 2 * 74329279 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
