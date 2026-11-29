Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 61). *)
Lemma NUM67X318 : 89375039 = 2 * 11731721 + 65911597.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
