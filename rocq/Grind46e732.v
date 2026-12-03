Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 674). *)
Lemma NUM78X3695 : 291481887 = 291481889 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
