Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 153). *)
Lemma NUM74X662 : 414058961 = S 414058960.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
