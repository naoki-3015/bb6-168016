Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 418). *)
Lemma NUM78X1634 : 1412820263 = 1412820265 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
