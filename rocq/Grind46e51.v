Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1043). *)
Lemma NUM78X1743 : 53696701 = 2 * 10981959 + 31732783.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
