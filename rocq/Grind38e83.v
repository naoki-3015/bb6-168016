Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 84). *)
Lemma NUM70X389 : 53167448 = 2 * 26583723 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
