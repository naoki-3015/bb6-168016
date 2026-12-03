Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1040). *)
Lemma NUM78X1719 : 53696707 = S 53696706.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
