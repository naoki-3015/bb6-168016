Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 980). *)
Lemma NUM78X2180 : 65244875 = S (S 65244873).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
