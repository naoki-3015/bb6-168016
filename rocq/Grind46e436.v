Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 407). *)
Lemma NUM78X70 : 1509873966 = 2 * 754936981 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
