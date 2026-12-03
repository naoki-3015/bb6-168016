Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 535). *)
Lemma NUM78X862 : 732351920 = 732351922 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
