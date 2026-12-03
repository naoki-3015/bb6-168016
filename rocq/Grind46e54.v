Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1046). *)
Lemma NUM78X16 : 53365151 = 2 * 10530725 + 32303701.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
