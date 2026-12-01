Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 181). *)
Lemma NUM74X566 : 169250167 = S 169250166.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
