Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 445). *)
Lemma NUM78X2380 : 1196246506 = 2 * 18410826 + 1159424854.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
