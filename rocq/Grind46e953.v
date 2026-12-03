Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 873). *)
Lemma NUM78X3183 : 105684738 = 105684740 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
