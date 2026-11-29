Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 170). *)
Lemma NUM69X474 : 46027035 = 46027037 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
